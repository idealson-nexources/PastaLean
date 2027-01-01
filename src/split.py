"""One function of a module, split between a translation and an interpreter.

`split(session, source, name)` finds in the function the calls that may run as translated Lean (*pure*), the
operations on lists and dicts whose law is known (*state*) and those that may run other Python code
(*interpreted*: the read of an attribute, `d[k]`, a method, any other call). An expression on integers of
several operators is translated (*pure*). A call that appends to its one list is translated
too (*writes*). It writes the program, on the operations of a
`PastaLean.Split.Runtime` that the interpreter gives, and a certificate. Only a proposal: the backend reads the
function again, computes the regions again, and proves what the program does (`PyVerify/Strict/SplitTask.lean`).
"""
import ast
import json
import re
import symtable

from .imports import Kept, without_imports
from .transpile import driver
from .strict import FIXED, RELATIONS, SIGNS, Outside, digest, lists

OPS = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}
RELS = {ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge", ast.Eq: "eq", ast.NotEq: "ne"}


def signature(fn):
    a = fn.args
    if fn.decorator_list or fn.type_params or a.defaults or a.kwonlyargs or a.vararg or a.kwarg or a.posonlyargs:
        raise Outside(f"signature of {fn.name}")
    names = [x.arg for x in a.args]
    if len({fn.name, *names}) != len(names) + 1 or {fn.name, *names} & FIXED:
        raise Outside(f"name-capture in {fn.name}")
    return names


def function(module, name):
    """The one definition of `name` at the top of the module."""
    defs = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    found = [n for n in module.body if isinstance(n, defs) and n.name == name]
    if len(found) != 1 or not isinstance(found[0], ast.FunctionDef):
        raise Outside(f"{name} is not one function of the module")
    return found[0]


def captures(text):
    """The first function of the file, `lambda` or generator expression that reads a variable of a function around it, or
    `__class__`: `(name, line, variable)`. Python keeps such a variable in a cell, which no operation of `Runtime` shows."""
    todo = [symtable.symtable(text, "<module>", "exec")]
    while todo:
        t = todo.pop(0)
        todo[:0] = t.get_children()
        if isinstance(t, symtable.Function) or t.get_type() not in ("module", "class"):
            # `.0` is the argument of a comprehension; a list, set or dict comprehension is run where it stands.
            inline = ".0" in getattr(t, "get_parameters", tuple)() and t.get_name() != "genexpr"
            free = [x.get_name() for x in t.get_symbols() if x.is_free()]
            if free and not inline:
                return t.get_name(), t.get_lineno(), min(free)
    return None


def outline(module, kept):
    """The module, with the names only of its functions and classes that are not in `kept`: what the backend looks at.
    So a statement of another function that the front end does not read is no reason to refuse this one."""
    defs = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
    stub = "def {}():\n    pass\n"
    body = [ast.parse(stub.format(n.name)).body[0] if isinstance(n, defs) and n.name not in kept else n
            for n in module.body]
    return ast.unparse(ast.Module(body, module.type_ignores))


def appends(g, c):
    """May a function of the rule for lists be a region that writes? Straight code: it raises nothing."""
    kinds = [x[0] for x in c["facts"] if len(x) == 2]
    return (kinds.count("live-int-list") == 1 and ast.unparse(g.returns or ast.Constant(None)) == "int"
            and not any(isinstance(n, (ast.For, ast.While, ast.Subscript)) for s in g.body for n in ast.walk(s)))


def propose(module, name):
    """The certificate for `name`, the lines of its program, and the pure functions."""
    fn = function(module, name)
    names = signature(fn)
    arity, callees, ops, calls, lines, temps = len(names), {}, [], [], [], 0
    frees = {}  # the names called that the interpreter calls, and why

    def emit(depth, line):
        lines.append("  " * depth + line)

    def op(kind, text, depth, line, result=True):
        """One operation: its region, and its line; gives the name of its result."""
        nonlocal temps
        if not ops or ops[-1][0] != kind:
            ops.append((kind, []))
            emit(depth, f"-- {kind}")
        ops[-1][1].append(text)
        if not result:
            return emit(depth, line)
        temps += 1
        emit(depth, f"let t{temps} ← {line}")
        return f"t{temps}"

    def translated(f):
        """May the call of `f` be a region? If not, the interpreter calls what the name gives."""
        if f in frees:
            return False
        try:
            callee(f)
        except Outside as why:
            frees[f] = str(why)
        return f not in frees

    def operators(node):
        return isinstance(node, ast.BinOp) and type(node.op) in OPS and 1 + operators(node.left) + operators(node.right)

    def arith(node, depth, parts):
        """The text for the certificate, the tree, and the code; `parts` gets the texts and the programs of the parts."""
        if operators(node):
            a, b = arith(node.left, depth, parts), arith(node.right, depth, parts)
            sign = SIGNS[type(node.op)]
            return f"({a[0]} {sign} {b[0]})", f"(.bin .{OPS[type(node.op)]} {a[1]} {b[1]})", f"({a[2]} {sign} {b[2]})"
        start = len(lines)
        text, term = expr(node, depth + 2)
        if term.startswith("(rt.int"):
            n = f"({text})" if text.startswith("-") else text
            return text, f"(.lit {n})", n
        body = [*lines[start:], "  " * (depth + 2) + f"pure {term}"]
        del lines[start:]
        parts.append((text, "\n".join(["  " * (depth + 1) + "do", *body])))
        return text, f"(.leaf {len(parts) - 1})", f"n {len(parts) - 1}"

    def callee(f):
        if f not in callees:
            g = function(module, f)
            signature(g)
            try:
                c = lists(g)
            except Outside as why:
                raise Outside(f"{f} is not a pure region: {why}") from None
            facts = [x[0] for x in c["facts"]]
            if "allocation-unobserved" in facts:
                raise Outside(f"{f} is not a pure region: it makes a list")
            writes = c["mode"] != "value"
            if writes and not appends(g, c):
                raise Outside(f"{f} writes, and is not straight code on one list that returns an integer")
            callees[f] = dict(node=g, certificate=c, writes=writes, uses=[x[8:] for x in facts if x.startswith("builtin-")],
                              kinds=[x[0] for x in c["facts"] if len(x) == 2])
        return callees[f]

    def atom(node):
        """The text for the certificate, and the term."""
        match node:
            case ast.Constant(value=n) if type(n) is int:
                return str(n), f"(rt.int {n})"
            case ast.UnaryOp(ast.USub(), ast.Constant(value=n)) if type(n) is int:
                return str(-n), f"(rt.int ({-n}))"
            case ast.Name(x) if x in names:
                return (f"v{names.index(x)}",) * 2
        raise Outside(f"{type(node).__name__} where a name or a constant is expected")

    def expr(node, depth):
        match node:
            case ast.Attribute(x, attr):
                text, term = expr(x, depth)
                text += f".{attr}"
                return text, op("interpreted", text, depth, f"rt.attr {term} {json.dumps(attr)}")
            case ast.Subscript(x, ast.Constant(value=str() as k)):
                text, term = expr(x, depth)
                key = json.dumps(k, ensure_ascii=False)
                if not k.isascii() or not k.isprintable():
                    raise Outside("key")
                return f"{text}[{key}]", op("state", f"{text}[{key}]", depth, f"rt.item {term} {key}")
            case ast.Subscript(x, k) if not isinstance(k, ast.Slice):
                x, k = expr(x, depth), expr(k, depth)
                text = f"{x[0]}[{k[0]}]"
                return text, op("interpreted", text, depth, f"rt.get {x[1]} {k[1]}")
            case ast.Call(ast.Attribute(x, method), args, []):
                text, term = expr(x, depth)
                text += f".{method}"
                found = op("interpreted", text, depth, f"rt.attr {term} {json.dumps(method)}")
                args = [expr(a, depth) for a in args]
                text += f"({', '.join(a for a, _ in args)})"
                return text, op("interpreted", text, depth, f"rt.call {found} [{', '.join(t for _, t in args)}]")
            case ast.BinOp() if operators(node) > 1 and any(
                    not isinstance(n, (ast.BinOp, ast.UnaryOp, ast.Constant, ast.operator, ast.unaryop)) for n in ast.walk(node)):
                parts = []
                text, tree, code = arith(node, depth, parts)
                calls.append((None, [text, *(t for t, _ in parts)]))
                region = f"expression {sum(f is None for f, _ in calls)}"
                body = ",\n".join(p for _, p in parts)
                return text, op("pure", text, depth, f"rt.arith {json.dumps(region)} {tree} (fun n => {code}) [] [\n{body}]")
            case ast.BinOp(a, o, b) if type(o) in OPS:
                a, b = expr(a, depth), expr(b, depth)
                text = f"({a[0]} {SIGNS[type(o)]} {b[0]})"
                return text, op("state", text, depth, f"rt.bin .{OPS[type(o)]} {a[1]} {b[1]}")
            case ast.Compare(a, [ast.Is()], [b]):
                a, b = expr(a, depth), expr(b, depth)
                text = f"({a[0]} is {b[0]})"
                return text, f"(rt.bool {op('state', text, depth, f'rt.same {a[1]} {b[1]}')})"
            case ast.Call(ast.Name("len"), [x], []) if "len" not in names:
                f = op("state", "len", depth, 'rt.load "len"')  # before the argument, as Python does
                text, term = expr(x, depth)
                return f"len({text})", op("state", f"len({text})", depth, f"rt.call {f} [{term}]")
            case ast.Call(ast.Name(f), args, []) if f not in names and not translated(f):
                found = op("state", f, depth, f"rt.load {json.dumps(f)}")
                args = [expr(a, depth) for a in args]
                text = f"{f}({', '.join(a for a, _ in args)})"
                return text, op("interpreted", text, depth, f"rt.call {found} [{', '.join(t for _, t in args)}]")
            case ast.Call(ast.Name(f), args, []) if f not in names:
                c = callee(f)
                found = op("state", f, depth, f"rt.load {json.dumps(f)}")
                args = [expr(a, depth) for a in args]
                if len(args) != len(c["kinds"]):
                    raise Outside("number of arguments")
                calls.append((f, [a for a, _ in args]))
                kinds = [{"exact-int": "int", "live-int-list": "ints"}[k] for k in c["kinds"]]
                if c["writes"]:
                    code = " ".join([f] + ["r" if k == "ints" else f"(PastaLean.Split.intAt gs {i})"
                                           for i, k in enumerate(kinds)])
                    own = f"(PastaLean.Split.intsAt gs {kinds.index('ints')})"
                    code = f"PastaLean.Split.appended (fun r => {code}) {own}"
                else:
                    code = " ".join([f + "_array"] + [f"(PastaLean.Split.{k}At gs {i})" for i, k in enumerate(kinds)])
                text = f"{f}({', '.join(a for a, _ in args)})"
                return text, op("writes" if c["writes"] else "pure", text, depth, (
                    f"rt.{'writes' if c['writes'] else 'region'} {found} {json.dumps(f)} [{', '.join(map(json.dumps, c['uses']))}] "
                    f"[{', '.join('.' + k for k in kinds)}] (fun gs => {code}) [{', '.join(t for _, t in args)}]"))
        return atom(node)

    def test(node, depth):
        match node:
            case ast.Compare(a, [ast.Is() | ast.IsNot() as o], [b]):
                a, b = expr(a, depth), expr(b, depth)
                text = f"{a[0]} is {b[0]}"
                t = op("state", text, depth, f"rt.same {a[1]} {b[1]}")
                return ("not " + text, f"!{t}") if isinstance(o, ast.IsNot) else (text, t)
            case ast.Compare(a, [o], [b]) if type(o) in RELS:
                a, b = expr(a, depth), expr(b, depth)
                text = f"{a[0]} {RELATIONS[type(o)]} {b[0]}"
                return text, op("state", text, depth, f"rt.rel .{RELS[type(o)]} {a[1]} {b[1]}")
        raise Outside(f"condition {type(node).__name__}")

    def mark(word):
        if not ops or ops[-1][0] != "state":
            ops.append(("state", []))
        ops[-1][1].append(word)

    def bound(body):
        return {n.id for b in body for n in ast.walk(b) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}

    before = 0  # where a name that a branch binds first is declared; the backend refuses a read of it unbound

    def block(body, depth):
        nonlocal before
        said = ""
        for i, node in enumerate(body):
            end = i == len(body) - 1
            match node:
                case ast.Pass():
                    pass
                case ast.Return(ast.Tuple([a, b])) if end:
                    a, b = expr(a, depth), expr(b, depth)
                    said += f"return {a[0]}, {b[0]}; "
                    emit(depth, f"return rt.pair {a[1]} {b[1]}")
                    return said, True
                case ast.Return(x) if x is not None and end:
                    text, term = expr(x, depth)
                    said += f"return {text}; "
                    emit(depth, f"return {term}")
                    return said, True
                case ast.Assign([ast.Name(x)], e) | ast.AnnAssign(ast.Name(x), _, e, 1) if e is not None:
                    text, term = expr(e, depth)
                    if x == fn.name or x in FIXED or x in callees or x in frees:
                        raise Outside(f"name-capture: {x}")
                    new = x not in names
                    if new:
                        names.append(x)
                    v = f"v{names.index(x)}"
                    said += f"{v} = {text}; "
                    if new and depth > 2:
                        lines.insert(before, f"    let mut {v} := rt.unit")
                        new = False
                    emit(depth, f"let mut {v} := {term}" if new else f"{v} := {term}")
                    emit(depth, f"rt.put fr {names.index(x)} {v}")
                case ast.Expr(ast.Call(ast.Attribute(x, "append"), [a], [])):
                    text, term = expr(x, depth)
                    a, value = atom(a)
                    said += f"{text}.append({a}); "
                    op("state", f"{text}.append({a})", depth, f"rt.append {term} {value}", result=False)
                case ast.Expr(x):
                    said += expr(x, depth)[0] + "; "
                case ast.If(t, yes, no):
                    if depth == 2:
                        before = len(lines)
                    text, term = test(t, depth)
                    mark("if")
                    emit(depth, f"if {term} then")
                    a, ra = block(yes, depth + 1)
                    if not ra:
                        emit(depth + 1, "pure ()")
                    mark("else")
                    emit(depth, "else")
                    b, rb = block(no, depth + 1)
                    if not rb:
                        emit(depth + 1, "pure ()")
                    mark("end")
                    said += f"if {text} [ {a}] else [ {b}]; "
                    if ra and rb:
                        if not end:
                            raise Outside("code after return")
                        return said, True
                case _:
                    raise Outside(f"statement {type(node).__name__}")
        return said, False

    said, returned = block(fn.body, 2)
    if not returned:
        emit(2, "return rt.unit")
    if not calls:
        raise Outside(next(iter(frees.values()), "no pure region"))
    if name in callees or name in frees:
        raise Outside("recursion")
    checks = [["quiet"]]
    for f, args in calls:
        if f is None:
            checks += [["exact-int", a] for a in args[1:]]
            continue
        c = callees[f]
        checks += [["quiet"], ["kept", f], ["still", *c["uses"]]]
        checks += [["exact-int" if k == "exact-int" else "list-of-exact-ints", a] for k, a in zip(c["kinds"], args)]
    loops = [f for f, c in callees.items() if any(isinstance(n, (ast.For, ast.While)) for n in ast.walk(c["node"]))]
    certificate = dict(
        mode="split", function=name, body=said,
        callees=[dict(name=f, uses=c["uses"], facts=c["certificate"]["facts"], body=c["certificate"]["body"])
                 for f, c in callees.items()],
        regions=[[k, texts] for k, texts in ops],
        expressions=[args[0] for f, args in calls if f is None], checks=checks, assumes=["faithful-interpreter", "runtime-laws"],
        cost=dict(copies=[a for f, args in calls if f for k, a in zip(callees[f]["kinds"], args) if k == "live-int-list"],
                  loops=loops, handed=sum(len(texts) for k, texts in ops if k == "interpreted")))
    vs = [f"v{i}" for i in range(arity)]
    program = "\n".join([
        "-- " + ", ".join(f"v{i}: {n}" for i, n in enumerate(names)),
        f"def {name} {{m : Type → Type}} [Monad m] {{V : Type}} (rt : PastaLean.Split.Runtime m V)"
        + f" ({' '.join(vs)} : V)" * bool(vs) + " : m V := do", f"  if ← rt.quiet then rt.frame [{', '.join(vs)}] fun fr => do",
        *[f"    let mut {v} := {v}" for v in vs if v[1:].isdigit() and names[int(v[1:])] in bound(fn.body)],
        *lines, f"  else rt.whole [{', '.join(vs)}]", ""])
    return certificate, program, callees


def remark(cost):
    """What the split may gain, in words; a count, not a measure."""
    said = []
    if cost["copies"]:
        said.append(f"the content of {', '.join(cost['copies'])} is read whole where a pure region begins")
    said.append(f"the loop of {', '.join(cost['loops'])} runs as compiled Lean: a gain for long lists only"
                if cost["loops"] else "no pure region has a loop: the checks cost more than they save")
    if cost["handed"]:
        said.append(f"{cost['handed']} operation(s) go to the interpreter and gain nothing")
    return "; ".join(said)


def on_own(code, name):
    """The emitted definition of `name`, on a heap that holds its list alone."""
    found = re.search(rf"^def {re.escape(name)} :=.*?(?=\n\n|\nend |\Z)", code, re.M | re.S)
    if not found or found[0].count("(PastaLean.HeapM Val)") != 1:
        raise Outside(f"the program of {name}")
    return found[0].replace("(PastaLean.HeapM Val)", "(PastaLean.HeapM PastaLean.Split.Own)")


def on_arrays(code, name):
    """The emitted definition of `name`, and the same text on arrays."""
    found = re.search(rf"^def {re.escape(name)} :=.*?(?=\n\n|\nend |\Z)", code, re.M | re.S)
    if not found:
        raise Outside(f"the program of {name}")
    text = found[0]
    return text + "\n\n" + text.replace(f"def {name} :=", f"def {name}_array :=", 1).replace("List Int", "Array Int")


HEAD = """import PastaLean

open PastaLean

set_option linter.all false

namespace PastaLean.User.Root
"""


def split(session, source: bytes, name: str):
    """A versioned decision and, only when the backend has proved the split, its program."""
    info = dict(schema=1, source=digest(source), name=name, status="refused", reason=None)
    try:
        module = ast.parse(source.decode("utf-8"), feature_version=(3, 12))
        closure = captures(source.decode("utf-8"))
    except (UnicodeError, SyntaxError, ValueError):
        return dict(info, reason="invalid-source"), None
    try:
        if closure:
            raise Outside("closure: `{}`, line {}, captures `{}`".format(*closure))
        try:
            module = without_imports(source.decode("utf-8"), module)[1]
        except Kept:
            pass  # The interpreter runs the import, and is asked what each name gives.
        certificate, program, callees = propose(module, name)
        parts = [HEAD]
        for f, c in callees.items():
            result = session.translate(
                ast.unparse(c["node"]), target="command", mode="run", best_effort=False, heap=c["writes"],
                generic_element=None, library_namespace=None, imports_add=True, prove_asserts=False)
            if not result.ok or result.degraded:
                raise Outside(f"{f} is not translated: {result.error}")
            parts.append((on_own if c["writes"] else on_arrays)(result.lean_code, f) + "\n")
    except Outside as why:
        return dict(info, reason="outside", detail=str(why)), None
    code = "\n".join([*parts, program, "end PastaLean.User.Root\n"])
    info.update(certificate=certificate, remark=remark(certificate["cost"]))
    try:
        ir = session.to_json_ir(outline(module, {name, *callees}))
    except NotImplementedError as why:
        return dict(info, reason="outside", detail=f"the module: {why}"), None
    if driver._LAST_RENAMED:
        info["renamed"] = dict(driver._LAST_RENAMED)
    verdict = session.certify(ir, certificate, code)
    if not verdict.get("accepted"):
        info["error"] = {k: verdict.get(k) for k in ("stage", "why", "error") if verdict.get(k)}
        return dict(info, reason="certificate-refused"), None
    info.update(status="split", emitted=digest(code.encode()),
                proved={k: verdict[k] for k in ("function", "theorem", "axioms", "premises")})
    return info, code
