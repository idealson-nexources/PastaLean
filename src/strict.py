"""Opt-in, fail-closed candidate selection for single-function modules, by rules.

A function is admitted when the backend accepts its certificate and proves that the emitted definition is
the function read in the IR (`PastaLean/PyVerify/Strict`). No list of functions or digests is consulted:
the digests are given for traceability. The caller must discharge the listed facts.
Annotations alone do not establish the types of values at a call site.
"""
import ast
import hashlib


def span(node):
    return [node.lineno, node.col_offset, node.end_lineno, node.end_col_offset]


def digest(data):
    return hashlib.sha256(data).hexdigest()


FIXED = {"len", "int", "list", "range", "ValueError"}  # their meaning is part of the fragment
TYPES = {"int": "int", "list[int]": "ints", "list[list[int]]": "rows"}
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


def propose(fn):
    """The certificate of one function, and the name of its rule. Only a proposal: the backend reads the
    function again, from the IR, and refuses any difference (`PastaLean/PyVerify/Strict`)."""
    try:
        return straight(fn)
    except Outside as why:
        if str(why) in ("signature", "name-capture", "type"):
            raise
        try:
            return flow(fn), "flow"
        except Outside as other:
            raise Outside(f"{why}, {other}") from None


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


def straight(fn):
    """The certificate of one function: mode, facts, places read and written, and the body with the
    parameters numbered, in program order."""
    a = fn.args
    if fn.decorator_list or fn.type_params or a.defaults or a.kwonlyargs or a.vararg or a.kwarg or a.posonlyargs:
        raise Outside("signature")
    names = [x.arg for x in a.args]
    if len({fn.name, *names}) != len(names) + 1 or {fn.name, *names} & FIXED:
        raise Outside("name-capture")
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
    order = ["exact-int", "live-int-list", "live-list-of-int-lists", "at-least-edges", "builtin-len",
             "builtin-range", "builtin-ValueError", "append-succeeds"]
    result = []
    for fact in sorted(facts, key=lambda f: order.index(f[0])):
        name = {"live-int-list": "live-int-lists"}.get(fact[0], fact[0])
        if name == "at-least-edges":
            name = "at-least-two-edges" if fact[2] == 2 else f"at-least-{fact[2]}-edges"
        if name not in result:
            result.append(name)
    return result


def candidate(session, source: bytes, requested="auto"):
    """Return a versioned decision and, only for supported shapes, a strict translation."""
    info = dict(schema=1, source=digest(source), requested=requested, mode=None, rule=None,
                facts=[], span=None, status="refused", reason=None)

    def reject(reason):
        info["reason"] = reason
        return info, None

    try:
        text = source.decode("utf-8")
        tree = ast.parse(text, feature_version=(3, 12))
    except (UnicodeError, SyntaxError):
        return reject("invalid-source")
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        return reject("single-function-required")
    fn = tree.body[0]
    info.update(name=fn.name, span=span(fn), nodes=[
        [type(n).__name__, span(n)] for n in ast.walk(fn) if hasattr(n, "lineno")
    ])
    try:
        certificate, rule = propose(fn)
    except Outside as why:
        info["detail"] = str(why)
        return reject("unsupported-effects-or-types")
    mode = certificate["mode"]
    info.update(rule=rule, mode=mode, facts=labels(certificate["facts"]), certificate=certificate)
    if requested not in ("auto", mode):
        return reject("observable-state-requires-heap" if mode == "heap" else "mode-outside-rule")
    trace = {}
    result = session.translate(text, target="command", mode="run", best_effort=False, heap=mode == "heap",
                               generic_element=None, library_namespace=None, imports_add=True,
                               prove_asserts=False, trace=trace)
    if not result.ok or result.degraded or result.counterexamples:
        info["error"] = result.error
        return reject("failed-or-degraded")
    verdict = session.certify(trace["frontend"], certificate, result.lean_code)
    if not verdict.get("accepted"):
        info["error"] = {k: verdict.get(k) for k in ("stage", "why", "error") if verdict.get(k)}
        return reject("certificate-refused")
    info.update(status="candidate", emitted=digest(result.lean_code.encode()), trace=trace,
                proved={k: verdict[k] for k in ("function", "theorem", "axioms")})
    return info, result
