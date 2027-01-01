"""Opt-in, fail-closed candidate selection for single-function modules, by rules.

A function is admitted when the backend accepts its certificate and proves that the emitted definition is
the function read in the IR (`PastaLean/PyVerify/Strict`). No list of functions or digests is consulted:
the digests are given for traceability. The caller must discharge the listed facts.
Annotations alone do not establish the types of values at a call site.
"""
import ast
import copy
import hashlib
import io
import json
import tokenize


def span(node):
    return [node.lineno, node.col_offset, node.end_lineno, node.end_col_offset]


def decoded(source: bytes) -> str:
    """The text as Python reads it, when that is UTF-8: a declaration of another encoding is refused."""
    if tokenize.detect_encoding(io.BytesIO(source).readline)[0] != "utf-8":
        raise SyntaxError("another encoding")
    return source.decode("utf-8")


def digest(data):
    return hashlib.sha256(data).hexdigest()


FIXED = {"len", "int", "list", "range", "enumerate", "ValueError", "__builtins__"}  # their meaning is part of the fragment
TYPES = {"int": "int", "list[int]": "ints", "list[list[int]]": "rows"}
#: What a function gives, in the words of a summary (`modules.py`); a truth value is none of them.
RESULT_KINDS = {"int": "exact-int", "ints": "live-int-list", None: "none"}
#: The shapes of the first witnesses, now only names: they decide nothing.
SHAPES = {
    (("int",), "return (v0 * v0)"): "int-square",
    (("ints", "ints", "int"), "v0.append(v2); return len(v1)"): "append-length",
    (("rows", "int"), "v0[0].append(v1); return len(v0[1])"): "nested-append-length",
    (("ints", "int"), "raise"): "raise",
    (("ints", "int"), "v0.append(v1); raise"): "append-raise",
}


class Outside(Exception):
    """The function is not in the fragment."""


class Escapes(Outside):
    """A list that the function made can be reached by another name than its own."""


def propose(fn):
    """The certificate of one function, and the name of its rule. Only a proposal: the backend reads the
    function again, from the IR, and refuses any difference (`PastaLean/PyVerify/Strict`)."""
    try:
        return straight(fn)
    except Outside as why:
        if str(why) in ("signature", "name-capture"):
            raise
        if str(why) == "type":
            try:
                return shelves(fn), "shelves"
            except Outside as other:
                raise type(other)(f"{why}, {other}") from None
        try:
            return flow(fn), "flow"
        except Outside as other:
            try:
                return lists(fn), "lists"
            except Outside as last:
                raise type(last)(f"{why}, {other}, {last}") from None


SIGNS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}
RELATIONS = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}


def flow(fn):
    """An integer function with branches, locals and `for i in range(n)`. The names are numbered in the order
    in which the text binds them; whether each path binds them is checked by the backend alone."""
    names = [a.arg for a in fn.args.args]
    if any(a.annotation is None or ast.unparse(a.annotation) != "int" for a in fn.args.args) or (
            fn.returns is None or ast.unparse(fn.returns) != "int"):
        raise Outside("type")
    loops = False

    def expr(node):
        match node:
            case ast.Constant(value=n) if type(n) is int:
                return str(n)
            case ast.Name(x) if x in names:
                return f"v{names.index(x)}"
            case ast.UnaryOp(ast.USub(), x):
                return f"(-{expr(x)})"
            case ast.BinOp(x, op, y) if type(op) in SIGNS:
                return f"({expr(x)} {SIGNS[type(op)]} {expr(y)})"
        raise Outside(type(node).__name__)

    def target(node):
        if not isinstance(node, ast.Name) or node.id == fn.name or node.id in FIXED:
            raise Outside("target")
        if node.id not in names:
            names.append(node.id)
        return f"v{names.index(node.id)}"

    def block(body):
        nonlocal loops
        said = ""
        for i, node in enumerate(body):
            match node:
                case ast.Pass():
                    pass
                case ast.Return(x) if x is not None and i == len(body) - 1:
                    said += f"return {expr(x)}; "
                case ast.Assign([x], e):
                    e = expr(e)
                    said += f"{target(x)} = {e}; "
                case ast.AnnAssign(x, ast.Name("int"), e, 1) if e is not None:
                    e = expr(e)
                    said += f"{target(x)} = {e}; "
                case ast.AugAssign(x, op, e) if type(op) in SIGNS:
                    x = expr(x)
                    said += f"{x} = ({x} {SIGNS[type(op)]} {expr(e)}); "
                case ast.If(ast.Compare(a, [op], [b]), yes, no) if type(op) in RELATIONS:
                    test = f"{expr(a)} {RELATIONS[type(op)]} {expr(b)}"
                    yes = block(yes)
                    said += f"if {test} [ {yes}] else [ {block(no)}]; "
                case ast.For(x, ast.Call(ast.Name("range"), [n], []), inner, []):
                    loops, n = True, expr(n)
                    x = target(x)
                    said += f"for {x} in range({n}) [ {block(inner)}]; "
                case _:
                    raise Outside(type(node).__name__)
        return said

    arity = len(names)
    said = block(fn.body)
    return dict(mode="value", facts=[["exact-int", x] for x in range(arity)] + [["builtin-range"]] * loops,
                reads=[], writes=[], body=said)


def lists(fn):
    """A function with branches, integer locals and loops, whose lists are parameters or made in it. A list
    has one name, never leaves by it, and grows by `append` alone. Numbered as `flow`."""
    names = [a.arg for a in fn.args.args]
    types = {a.arg: TYPES.get(ast.unparse(a.annotation)) if a.annotation else None for a in fn.args.args}
    result = ast.unparse(fn.returns) if fn.returns else None
    arity, reads, writes, seen = len(names), [], [], set()

    def slot(node, kind):
        if not isinstance(node, ast.Name) or types.get(node.id) != kind:
            raise Outside("name-or-type")
        return names.index(node.id)

    def seq(node, into):
        x = slot(node, "ints")
        if x < arity:
            into.append([x])
        return f"v{x}"

    def leaves(node, how):
        """Refuses a list made here that `node` gives away; its length, an item and a method do not."""
        match node:
            case ast.Name(x) if types.get(x) == "ints" and names.index(x) >= arity:
                raise Escapes(f"{x} is {how}")
            case ast.Call(ast.Name("len"), [ast.Name()], []) | ast.Attribute(ast.Name()) if how != "captured":
                return
            case ast.Subscript(ast.Name(), k) if how != "captured" and not isinstance(k, ast.Slice):
                return leaves(k, how)
        for n in ast.iter_child_nodes(node):
            leaves(n, how)

    def expr(node):
        match node:
            case ast.Constant(value=n) if type(n) is int:
                return str(n)
            case ast.Name() if types.get(node.id) == "int":
                return f"v{names.index(node.id)}"
            case ast.UnaryOp(ast.USub(), x):
                return f"(-{expr(x)})"
            case ast.BinOp(x, op, y) if type(op) in SIGNS:
                return f"({expr(x)} {SIGNS[type(op)]} {expr(y)})"
            case ast.Call(ast.Name("len"), [xs], []):
                seen.add("builtin-len")
                return f"len({seq(xs, reads)})"
            case ast.Subscript(xs, k) if not isinstance(k, ast.Slice):
                k = expr(k)
                return f"{seq(xs, reads)}[{k}]"
            case ast.Call():
                leaves(node, "passed")
            case ast.List() | ast.Tuple() | ast.Dict() | ast.Set():
                leaves(node, "stored")
            case ast.Lambda():
                leaves(node, "captured")
        raise Outside(type(node).__name__)

    def stored(node):
        if isinstance(node, ast.Name):
            leaves(node, "stored")
        return expr(node)

    def bind(node, kind):
        if not isinstance(node, ast.Name) or node.id == fn.name or node.id in FIXED:
            raise Outside("target")
        if types.setdefault(node.id, kind) != kind or (kind == "ints" and node.id in names[:arity]):
            raise Outside("type of a local")
        if node.id not in names:
            names.append(node.id)
        return f"v{names.index(node.id)}"

    def block(body):
        said = ""
        for i, node in enumerate(body):
            match node:
                case ast.Pass():
                    pass
                case ast.Return(x) if x is not None and i == len(body) - 1 and result == "int":
                    if isinstance(x, ast.Name):
                        leaves(x, "returned")
                    said += f"return {expr(x)}; "
                case ast.Return(x) if x is not None:
                    leaves(x, "returned")
                    raise Outside("Return")
                case ast.Assign([x], ast.List(es)) | ast.AnnAssign(x, ast.Subscript(), ast.List(es), 1) \
                        if isinstance(node, ast.Assign) or ast.unparse(node.annotation) == "list[int]":
                    es = ", ".join(map(stored, es))
                    said += f"{bind(x, 'ints')} = [{es}]; "
                    seen.add("allocation-unobserved")
                case ast.Assign([ast.Tuple(xs)], ast.Tuple(es)) if len(xs) == len(es) and all(
                        isinstance(e, ast.Constant) and type(e.value) is int for e in es):
                    said += "".join(f"{bind(x, 'int')} = {e.value}; " for x, e in zip(xs, es))
                case ast.Assign([x], e) | ast.AnnAssign(x, ast.Name("int"), e, 1) if e is not None:
                    if isinstance(e, ast.Name):
                        leaves(e, "given a second name" if isinstance(x, ast.Name) else "stored")
                    e = expr(e)
                    said += f"{bind(x, 'int')} = {e}; "
                case ast.AugAssign(x, op, e) if type(op) in SIGNS:
                    x = f"v{slot(x, 'int')}"
                    said += f"{x} = ({x} {SIGNS[type(op)]} {expr(e)}); "
                case ast.Expr(ast.Call(ast.Attribute(xs, "append"), [e], [])):
                    seen.add("append-succeeds")
                    e = stored(e)
                    said += f"{seq(xs, writes)}.append({e}); "
                case ast.If(ast.Compare(a, [op], [b]), yes, no) if type(op) in RELATIONS:
                    test = f"{expr(a)} {RELATIONS[type(op)]} {expr(b)}"
                    yes = block(yes)
                    said += f"if {test} [ {yes}] else [ {block(no)}]; "
                case ast.While(ast.Compare(a, [op], [b]), inner, []) if type(op) in RELATIONS:
                    seen.add("loop")
                    said += f"while {expr(a)} {RELATIONS[type(op)]} {expr(b)} [ "
                    said += f"{block(inner)}]; "
                case ast.For(x, src, inner, []):
                    seen.add("loop")
                    if isinstance(src, ast.Call):
                        match src:
                            case ast.Call(ast.Name("range"), [n], []):
                                seen.add("builtin-range")
                                src = f"range({expr(n)})"
                            case _:
                                leaves(src, "passed")
                                raise Outside("loop")
                    else:
                        src = seq(src, reads)
                    x = bind(x, "int")
                    said += f"for {x} in {src} [ {block(inner)}]; "
                case ast.Expr(ast.Call()):
                    leaves(node.value, "passed")
                    raise Outside("Call")
                case ast.FunctionDef():
                    leaves(node, "captured")
                    raise Outside("FunctionDef")
                case _:
                    raise Outside(type(node).__name__)
        return said

    said = block(fn.body)  # first: an escape says more than the type of the sink
    if not set(types.values()) <= {"int", "ints"} or result not in ("int", "None"):
        raise Outside("type")
    heap = result == "None" or bool(writes)
    if heap and "loop" in seen:
        raise Outside("loop-in-heap-mode")
    facts = [[{"int": "exact-int", "ints": "live-int-list"}[types[n]], x] for x, n in enumerate(names[:arity])]
    facts += [[f] for f in ("builtin-len", "builtin-range", "append-succeeds", "allocation-unobserved") if f in seen]
    return dict(mode="heap" if heap else "value", facts=facts, reads=reads, writes=writes, body=said)


def shelves(fn):
    """A function on lists held in a dict with text keys: the names and the keys of a list may be several.
    Numbered as `flow`."""
    kinds = {"int": "int", "str": "text", "list[int]": "ints", "dict[str, list[int]]": "shelf"}
    names = [a.arg for a in fn.args.args]
    types = {a.arg: kinds.get(ast.unparse(a.annotation)) if a.annotation else None for a in fn.args.args}
    result = {"int": "int", "bool": "bool", "None": "none", "tuple[int, bool]": "pair"}.get(
        ast.unparse(fn.returns) if fn.returns else None)
    if None in types.values() or "shelf" not in types.values() or result is None or (
            {fn.name, *names} & {"str", "dict", "bool", "tuple"}):
        raise Outside("type")
    arity, reads, pushed, moved, keyed = len(names), [], [], [], []

    def slot(node, kind):
        if not isinstance(node, ast.Name) or types.get(node.id) != kind:
            raise Outside("name-or-type")
        return f"v{names.index(node.id)}"

    def has(node, kind):
        return isinstance(node, ast.Name) and types.get(node.id) == kind

    def key(node):
        if isinstance(node, ast.Constant) and type(node.value) is str:
            try:
                node.value.encode()
            except UnicodeEncodeError:
                raise Outside("key") from None
            return json.dumps(node.value, ensure_ascii=False)
        return slot(node, "text")

    def at(node):
        if isinstance(node, ast.Subscript):
            return f"{slot(node.value, 'shelf')}[{key(node.slice)}]"
        return slot(node, "ints")

    def read(node):
        reads.append(at(node))
        return reads[-1]

    def expr(node):
        match node:
            case ast.Constant(value=n) if type(n) is int:
                return str(n)
            case ast.Name():
                return slot(node, "int")
            case ast.UnaryOp(ast.USub(), x):
                return f"(-{expr(x)})"
            case ast.BinOp(x, op, y) if type(op) in SIGNS:
                return f"({expr(x)} {SIGNS[type(op)]} {expr(y)})"
            case ast.Call(ast.Name("len"), [x], []):
                if has(x, "shelf"):
                    reads.append(slot(x, "shelf"))
                    return f"len({reads[-1]})"
                return f"len({read(x)})"
            case ast.Subscript(xs, k) if not isinstance(k, ast.Slice):
                return f"{read(xs)}[{expr(k)}]"
        raise Outside(type(node).__name__)

    def test(node):
        match node:
            case ast.Compare(a, [ast.Is() | ast.IsNot() as op], [b]):
                return "not " * isinstance(op, ast.IsNot) + f"{read(a)} is {read(b)}"
            case ast.Compare(k, [ast.In() | ast.NotIn() as op], [d]):
                reads.append(slot(d, "shelf"))
                return "not " * isinstance(op, ast.NotIn) + f"{key(k)} in {reads[-1]}"
            case ast.Compare(a, [op], [b]) if type(op) in RELATIONS:
                return f"{expr(a)} {RELATIONS[type(op)]} {expr(b)}"
        raise Outside(type(node).__name__)

    def bind(node, kind):
        if not isinstance(node, ast.Name) or node.id == fn.name or node.id in FIXED:
            raise Outside("target")
        if types.setdefault(node.id, kind) != kind:
            raise Outside("type of a local")
        if node.id not in names:
            names.append(node.id)
        return f"v{names.index(node.id)}"

    def move(node):
        moved.append(at(node))
        reads.append(moved[-1])
        return moved[-1]

    def block(body):
        said = ""
        for i, node in enumerate(body):
            match node:
                case ast.Pass():
                    pass
                case ast.Return(x) if x is not None and i == len(body) - 1:
                    match result, x:
                        case "int", _:
                            said += f"return {expr(x)}; "
                        case "bool", _:
                            said += f"return {test(x)}; "
                        case "pair", ast.Tuple([a, b]):
                            said += f"return {expr(a)}, {test(b)}; "
                        case _:
                            raise Outside("Return")
                case ast.Assign([ast.Subscript(d, k)], x):
                    x = move(x)
                    keyed.append(slot(d, "shelf"))
                    said += f"{keyed[-1]}[{key(k)}] = {x}; "
                case ast.Delete([ast.Subscript(d, k)]):
                    keyed.append(slot(d, "shelf"))
                    said += f"del {keyed[-1]}[{key(k)}]; "
                case ast.Assign([x], e) | ast.AnnAssign(x, _, e, 1) if e is not None:
                    if isinstance(node, ast.AnnAssign) and ast.unparse(node.annotation) not in ("int", "list[int]"):
                        raise Outside("type of a local")
                    if isinstance(e, ast.List):
                        kind, e = "ints", f"[{', '.join(map(expr, e.elts))}]"
                    elif has(e, "ints") or (isinstance(e, ast.Subscript) and has(e.value, "shelf")):
                        kind, e = "ints", move(e)
                    else:
                        kind, e = "int", expr(e)
                    if isinstance(node, ast.AnnAssign) and kinds[ast.unparse(node.annotation)] != kind:
                        raise Outside("type of a local")
                    said += f"{bind(x, kind)} = {e}; "
                case ast.AugAssign(x, op, e) if type(op) in SIGNS:
                    x = slot(x, "int")
                    said += f"{x} = ({x} {SIGNS[type(op)]} {expr(e)}); "
                case ast.Expr(ast.Call(ast.Attribute(xs, "append"), [e], [])):
                    pushed.append(at(xs))
                    said += f"{pushed[-1]}.append({expr(e)}); "
                case ast.If(t, yes, no):
                    t = test(t)
                    yes = block(yes)
                    said += f"if {t} [ {yes}] else [ {block(no)}]; "
                case _:
                    raise Outside(type(node).__name__)
        return said

    said = block(fn.body)
    facts = [[{"int": "exact-int", "text": "exact-str", "ints": "live-int-list",
               "shelf": "live-dict-of-int-lists"}[types[n]], x] for x, n in enumerate(names[:arity])]
    facts += [["builtin-len"]] + [["append-succeeds"]] * bool(pushed) + [["dict-changes-succeed"]] * bool(keyed)
    # An `append` may reach a list that has moved by its other name.
    own = {f"v{x}" for x in range(arity, len(names))}
    writes = [p for p in dict.fromkeys(pushed + moved) if p not in own] if pushed else []
    return dict(mode="heap", facts=facts, reads=reads, writes=writes + [f"keys of {d}" for d in dict.fromkeys(keyed)],
                body=said)


def signature(fn):
    """The names of the parameters: plain ones, none of which hides a name of the fragment."""
    a = fn.args
    if fn.decorator_list or fn.type_params or a.defaults or a.kwonlyargs or a.vararg or a.kwarg or a.posonlyargs:
        raise Outside("signature")
    names = [x.arg for x in a.args]
    if len({fn.name, *names}) != len(names) + 1 or {fn.name, *names} & FIXED:
        raise Outside("name-capture")
    return names


def straight(fn):
    """The certificate of one function: mode, facts, places read and written, and the body with the
    parameters numbered, in program order."""
    names = signature(fn)
    a = fn.args
    types = [TYPES.get(ast.unparse(x.annotation)) if x.annotation else None for x in a.args]
    if None in types:
        raise Outside("type")
    reads, writes, said = [], [], []

    def param(node, *allowed):
        if not isinstance(node, ast.Name) or node.id not in names or types[names.index(node.id)] not in allowed:
            raise Outside("name-or-type")
        return names.index(node.id)

    def place(node):
        match node:
            case ast.Subscript(rows, ast.Constant(value=k)) if type(k) is int:
                return [param(rows, "rows"), k]
            case _:
                return [param(node, "ints")]

    def show(p):
        return f"v{p[0]}" + "".join(f"[{k}]" for k in p[1:])

    def expr(node):
        match node:
            case ast.Constant(value=n) if type(n) is int:
                return str(n)
            case ast.Name():
                return show([param(node, "int")])
            case ast.UnaryOp(ast.USub(), x):
                return f"(-{expr(x)})"
            case ast.BinOp(x, ast.Add() | ast.Sub() | ast.Mult() as op, y):
                sign = SIGNS[type(op)]
                return f"({expr(x)} {sign} {expr(y)})"
            case ast.Call(ast.Name("len"), [ast.Name(x) as arg], []) if x in names and types[names.index(x)] == "rows":
                reads.append([param(arg, "rows")])
            case ast.Call(ast.Name("len"), [arg], []):
                reads.append(place(arg))
            case _:
                raise Outside(type(node).__name__)
        return f"len({show(reads[-1])})"

    pure, raises, result = True, False, ast.unparse(fn.returns) if fn.returns else None
    for i, node in enumerate(fn.body):
        last = i == len(fn.body) - 1
        match node:
            case ast.Expr(ast.Call(ast.Attribute(at, "append"), [x], [])) if not last or result == "None":
                pure = False
                writes.append(place(at))
                said.append(f"{show(writes[-1])}.append({expr(x)})")
            case ast.Return(x) if last and x is not None and result == "int":
                said.append(f"return {expr(x)}")
            case ast.Raise(ast.Call(ast.Name("ValueError"), [ast.Constant(value=str() as text)], []), None) \
                    if last and result == "None":
                try:
                    text.encode()
                except UnicodeEncodeError:
                    raise Outside("message") from None
                pure, raises = False, True
                said.append(f"raise ValueError {text}")
            case _:
                raise Outside(type(node).__name__)
    facts = []
    for x, t in enumerate(types):
        facts.append([{"int": "exact-int", "ints": "live-int-list", "rows": "live-list-of-int-lists"}[t], x])
        edges = max((p[1] + 1 for p in reads + writes if len(p) == 2 and p[0] == x), default=0)
        if edges:
            facts.append(["at-least-edges", x, edges])
    facts += [["builtin-len"]] * bool(reads) + [["builtin-ValueError"]] * raises + [["append-succeeds"]] * bool(writes)
    certificate = dict(mode="value" if pure else "heap", facts=facts, reads=reads, writes=writes,
                       body="; ".join(said))
    shape = "; ".join(said[:-1] + ["raise"]) if raises else certificate["body"]
    return certificate, SHAPES.get((tuple(types), shape), "structural")


def labels(facts):
    """The facts without the parameters, in the words of the first witnesses."""
    order = ["exact-int", "exact-bool", "live-int-list", "live-list-of-int-lists", "live-list-of-bools", "at-least-edges", "builtin-len",
             "builtin-range", "builtin-enumerate", "builtin-ValueError", "append-succeeds", "allocation-unobserved", "exact-str",
             "live-dict-of-int-lists", "dict-changes-succeed", "functions-kept", "calls-succeed"]
    result = []
    for fact in sorted(facts, key=lambda f: order.index(f[0])):
        name = {"live-int-list": "live-int-lists"}.get(fact[0], fact[0])
        if name == "at-least-edges":
            name = "at-least-two-edges" if fact[2] == 2 else f"at-least-{fact[2]}-edges"
        if name not in result:
            result.append(name)
    return result


def candidate(session, source: bytes, requested="auto", facts=None, types="rules", entry=None, beside=None):
    """Return a versioned decision and, only for supported shapes, a strict translation.

    For a file of several functions: `entry` is the one that is called from outside (without it, each function that no
    other calls is one, and `entries` has the certificate of each), `facts` says the types of the
    arguments of the inner calls, and with `types="facts"` nothing else may say them (`docs/facts.md`). `beside`: the names
    of the modules that stand beside the file, if they are known (`imports.py`)."""
    if types not in ("rules", "facts"):
        raise ValueError(f"types must be 'rules' or 'facts', got {types!r}")
    info = dict(schema=1, source=digest(source), requested=requested, mode=None, rule=None,
                facts=[], span=None, status="refused", reason=None)

    def reject(reason):
        info["reason"] = reason
        return info, None

    try:
        text = decoded(source)
        tree = ast.parse(text, feature_version=(3, 12))
    except (UnicodeError, SyntaxError):
        return reject("invalid-source")
    from . import calls
    from .annotate import with_texts_read
    from .imports import Kept, without_imports
    try:
        text, tree, renamed, supposed = without_imports(text, tree, beside)
    except Kept as why:
        info["detail"] = str(why)
        return reject("single-function-required")
    if supposed:
        info["supposed"] = supposed
    # `"int"` says what `int` says: the backend is then given the tree, since the text has not these types.
    quoted = with_texts_read(tree) or renamed
    several = len(tree.body) > 1 and all(isinstance(n, ast.FunctionDef) for n in tree.body)
    if not several and (len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef)):
        return reject("single-function-required")
    if several and entry is None and len(roots := calls.entries(tree)) > 1:
        return each_entry(session, source, requested, facts, types, roots, beside)
    if several or facts is not None or entry is not None:
        return file_candidate(session, text, tree, info, reject, facts, types, entry, quoted)
    fn = tree.body[0]
    info.update(name=fn.name, span=span(fn), nodes=[
        [type(n).__name__, span(n)] for n in ast.walk(fn) if hasattr(n, "lineno")
    ])
    try:
        certificate, rule = propose(fn)
    except Outside as why:
        info["detail"] = str(why)
        # A loop that writes for the caller, an item write, a truth value: only `calls.py` and `blocks.py` read them.
        if type(why) is Outside and str(why) not in ("signature", "name-capture"):
            return file_candidate(session, text, tree, info, reject, facts, types, entry, quoted)
        return reject("local-list-escapes" if isinstance(why, Escapes) else "unsupported-effects-or-types")
    mode = certificate["mode"]
    info.update(rule=rule, mode=mode, facts=labels(certificate["facts"]), certificate=certificate)
    if requested not in ("auto", mode):
        return reject("observable-state-requires-heap" if mode == "heap" else "mode-outside-rule")
    info, result = certified(session, text, info, reject, copy.deepcopy(tree) if quoted else None)
    if result is None and requested in ("auto", "heap"):
        # An index that nothing keeps inside, a loop in a loop: `blocks.py` says how these end.
        other = dict(schema=1, source=info["source"], requested=requested, mode=None, rule=None, facts=[], span=None,
                     status="refused", reason=None, **{k: info[k] for k in ("supposed",) if k in info})
        again = file_candidate(session, text, tree, other, lambda why: (other.update(reason=why) or other, None), facts, types, entry, quoted)
        if again[1] is not None:
            return again
    return info, result


def each_entry(session, source, requested, facts, types, roots, beside=None):
    """A file where several functions are called from outside: a certificate for each, of the same emitted text."""
    done = []
    for root in roots:
        info, result = candidate(session, source, requested, facts, types, root, beside)
        done.append((info, result))
        if result is None:
            return info, None
        if result.lean_code != done[0][1].lean_code:
            info.update(status="refused", reason="entries-disagree")
            return info, None
    info, result = done[0]
    info["entries"] = [dict(name=i["name"], span=i["span"], facts=i["facts"], certificate=i["certificate"], proved=i["proved"])
                       for i, _ in done]
    info["results"] = {n: r for i, _ in done for n, r in i["results"].items()}
    return info, result


def file_candidate(session, text, tree, info, reject, facts, types, entry, quoted=False):
    """Functions that call each other: the rule `calls`, or `blocks` for what the first does not read."""
    from . import blocks, calls
    info.update(rule="calls", types=types, obligations=[], given=[], nodes=[
        [type(n).__name__, span(n)] for n in ast.walk(tree) if hasattr(n, "lineno")])
    try:
        typed, given = calls.prepare(tree, entry, facts, info["source"], types)
        info["given"] = given
        try:
            certificate, info["obligations"], readings = calls.propose(typed, entry)
        except calls.Unjustified:
            raise
        except Outside as why:
            try:
                certificate, info["obligations"], readings = blocks.propose(typed, entry)
            except calls.Unjustified:
                raise
            except Outside as other:
                raise Outside(f"{why}, {other}") from None
            info["rule"] = "blocks"
        bare = {o for g in given for o in g["obligations"]}
        for o in info["obligations"]:
            o["declared"] = o["id"] not in bare
        info["results"] = {n: RESULT_KINDS.get(r.result, r.result) for n, r in readings.items()}
        typed, results = calls.with_results(typed, readings)
        info["given"] = given + results
        fn = next(n for n in tree.body if n.name == certificate["entry"])
        info.update(name=fn.name, span=span(fn), mode="heap", certificate=certificate,
                    facts=labels(certificate["facts"]))
        info.pop("detail", None)
        unmet = calls.settle(info["obligations"], facts, info["source"], types)
    except calls.Untyped as why:
        info.update(detail=str(why), obligations=why.obligations)
        return reject("argument-types-disagree" if isinstance(why, calls.Disagree) else "argument-type-unjustified")
    except calls.Unjustified as why:
        info.update(detail=str(why), obligations=[dict(why.obligation, by=None)])
        return reject("argument-type-unjustified")
    except calls.FactRefused as why:
        info["detail"] = str(why)
        return reject("fact-refused")
    except Outside as why:
        info["detail"] = ", ".join(dict.fromkeys(filter(None, f"{info.get('detail') or ''}, {why}".split(", "))))
        if len(tree.body) == 1:  # refused by the rules for one function too
            info["rule"] = None
        code = str(why).split(":")[0]
        return reject(code if code in ("entry-not-unique", "entry-type-missing") else "unsupported-effects-or-types")
    if unmet:
        info["detail"] = calls.missing_types(unmet)
        return reject("argument-type-unjustified")
    if info["requested"] not in ("auto", "heap"):
        return reject("observable-state-requires-heap")
    return certified(session, text, info, reject, typed if info["given"] or quoted else None)


def certified(session, text, info, reject, tree=None):
    """The translation, once the backend has proved it; `info` has the certificate. `tree`: the one to translate, when
    it has types that the text has not."""
    mode, certificate = info["mode"], info["certificate"]
    trace = {}
    result = session.translate(text, target="command", mode="run", best_effort=False, heap=mode == "heap",
                               generic_element=None, library_namespace=None, imports_add=True,
                               prove_asserts=False, trace=trace, tree=tree)
    if not result.ok or result.degraded or result.counterexamples:
        info["error"] = result.error
        return reject("failed-or-degraded")
    if changed := trace.pop("renamed", None):
        info["renamed"] = changed
        if fixed := sorted(changed.keys() & {n for n, *_ in certificate.get("functions", ())} | changed.keys() & {info.get("name")}):
            info["detail"] = f"`{fixed[0]}`, a function, has a name that the emitted text uses itself"
            return reject("name-capture")
    verdict = session.certify(trace["frontend"], certificate, result.lean_code)
    if not verdict.get("accepted"):
        info["error"] = {k: verdict.get(k) for k in ("stage", "why", "error") if verdict.get(k)}
        return reject("certificate-refused")
    info.update(status="candidate", emitted=digest(result.lean_code.encode()), trace=trace,
                proved={k: verdict[k] for k in ("function", "theorem", "axioms", "premises", "hypotheses") if k in verdict or k == "premises"})
    return info, result
