"""One name for two things, which Lean would read in silence: a loop variable read after its loop, where a name around the function has it, and a variable
that is a boolean and then a number (`Bool` and `Int` are converted to each other). `docs`: TODO.md says what is not seen."""
import ast

_SCOPE = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)
_COMP = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def _own(node):
    """The nodes of a scope, without those of the functions in it."""
    todo = list(node.body)
    while todo:
        n = todo.pop()
        yield n
        if not isinstance(n, _SCOPE):
            todo.extend(ast.iter_child_nodes(n))


def _stores(nodes):
    return [(n.id, n.lineno) for n in nodes if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)]


def _reads(node, name):
    """Does this read `name`, but in a loop, a comprehension or a function that binds it?"""
    if isinstance(node, ast.Name):
        return node.id == name and isinstance(node.ctx, ast.Load)
    if isinstance(node, (ast.For, ast.AsyncFor)) and name in dict(_stores(ast.walk(node.target))):
        return any(_reads(n, name) for n in node.orelse)
    if isinstance(node, _COMP) and any(name in dict(_stores(ast.walk(g.target))) for g in node.generators):
        return False
    if isinstance(node, _SCOPE[:3]) and name in {a.arg for a in ast.walk(node.args) if isinstance(a, ast.arg)}:
        return False
    return any(_reads(n, name) for n in ast.iter_child_nodes(node))


def read_after(tree):
    """The line of such a loop and its variable, or `None`."""
    def names(scope):
        found = {n for n, _ in _stores(_own(scope))} | {n.name for n in _own(scope) if isinstance(n, _SCOPE) and not isinstance(n, ast.Lambda)}
        found |= {(a.asname or a.name).split(".")[0] for n in _own(scope) if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
        return found | {a.arg for a in ast.walk(getattr(scope, "args", ast.arguments())) if isinstance(a, ast.arg)}

    def look(scope, around):
        inner = around if isinstance(scope, ast.ClassDef) else around | names(scope)
        for f in _own(scope):
            if isinstance(f, ast.ClassDef):
                if found := look(f, inner):
                    return found
            elif isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                own = list(_own(f))
                params = {a.arg for a in ast.walk(f.args) if isinstance(a, ast.arg)}
                for loop in own:
                    if isinstance(loop, (ast.For, ast.AsyncFor)):
                        targets = {id(n) for m in own if isinstance(m, (ast.For, ast.AsyncFor)) for n in ast.walk(m.target)}
                        before = {n for n, line in _stores(m for m in own if id(m) not in targets) if line < loop.lineno}
                        for name in sorted({n for n, _ in _stores(ast.walk(loop.target))} & inner - params - before):
                            if any(_reads(s, name) for s in f.body):
                                return loop.lineno, name
                if found := look(f, inner):
                    return found
        return None
    return look(tree, set())


def _type(t):
    return t.get("id") if isinstance(t, dict) and t.get("node_type") == "Name" else None


def two_types(module):
    """The line and the name of a variable that is a boolean and a number, by the types that were inferred; or `None`."""
    returns = {n.get("name"): _type(n.get("returns")) for n in module.get("body", ()) if n.get("node_type") == "FunctionDef"}

    def boolean(v, known):
        match v:
            case {"node_type": "Compare"} | {"node_type": "Constant", "value": True | False} | {"node_type": "UnaryOp", "op": "not"}:
                return True
            case {"node_type": "Name", "id": name}:
                return known.get(name) == {"bool"}
            case {"node_type": "Call", "func": {"node_type": "Name", "id": name}}:
                return name == "bool" or returns.get(name) == "bool"
            case {"node_type": "BoolOp"}:
                return all(boolean(x, known) for x in v.get("values") or (v.get("left"), v.get("right")))
        return False

    def nodes(v):
        if isinstance(v, dict):
            yield v
            for x in v.values():
                if not (isinstance(x, dict) and x.get("node_type") in ("FunctionDef", "Lambda")):
                    yield from nodes(x)
        elif isinstance(v, list):
            for x in v:
                if not (isinstance(x, dict) and x.get("node_type") in ("FunctionDef", "Lambda")):
                    yield from nodes(x)

    def functions(v):
        for x in v.values() if isinstance(v, dict) else v if isinstance(v, list) else ():
            if isinstance(x, dict) and x.get("node_type") == "FunctionDef":
                yield x
            yield from functions(x)

    for f in functions(module):
        params = {a["arg"]: _type(a.get("annotation")) for a in f.get("args", {}).get("args", ()) if isinstance(a, dict)}
        own = [n for s in f.get("body", ()) if s.get("node_type") != "FunctionDef" for n in nodes(s)]
        known = {n: {t} for n, t in params.items()}
        for n in own:
            if n.get("_ty") and n.get("node_type") == "Name":
                known.setdefault(n["id"], set()).add(_type(n["_ty"]))
        for n in own:
            kind, target = n.get("node_type"), n.get("target")
            for t in nodes(target) if kind in ("Assign", "AnnAssign", "AugAssign", "For") else ():
                if t.get("node_type") == "Name" and _type(t.get("_ty")) in ("int", "float") and (
                        params.get(t["id"]) == "bool" or kind in ("Assign", "AnnAssign") and t is target and boolean(n.get("value"), known)):
                    return t.get("_line"), t["id"]
    return None
