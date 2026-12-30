"""Tuples that Lean's product does not tell from another: `(a,)` is `a`, and `(a, (b, c))` is `(a, b, c)`. Taken apart they are
right; shown as a whole, measured or compared they are not. `lone_tuple` finds the first kind where it is made, `merged` the
second where a type is known (`docs`: TODO.md says what is not seen)."""
import ast

_TYPES = {"tuple", "list", "dict", "set", "optional", "union", "callable", "iterable", "sequence", "literal", "generic", "protocol"}
_INT, _STR = {"id": "int"}, {"id": "str"}
_SHOWN = {"print", "str", "repr", "len", "format", "ascii", "hash"}


def lone_tuple(tree):
    """The line of a tuple of one that is used as a value, or `None`."""
    apart = set()
    for n in ast.walk(tree):
        for said in (getattr(n, "annotation", None), getattr(n, "returns", None)):
            if said:
                apart |= {id(m) for m in ast.walk(said)}
        if isinstance(n, ast.Subscript) and isinstance(n.value, ast.Name) and n.value.id.lower() in _TYPES:
            apart |= {id(m) for m in ast.walk(n.slice)}
        elif isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mod):
            apart.add(id(n.right))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in _SHOWN and any(
                isinstance(m, ast.Tuple) and not m.elts for a in n.args for m in ast.walk(a)):
            return n.lineno
        elif isinstance(n, ast.ExceptHandler):
            apart.add(id(n.type))
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("isinstance", "issubclass"):
            apart |= {id(a) for a in n.args}
    return next((n.lineno for n in ast.walk(tree) if isinstance(n, ast.Tuple) and isinstance(n.ctx, ast.Load)
                 and len(n.elts) == 1 and not isinstance(n.elts[0], ast.Starred) and id(n) not in apart), None)


def _parts(t):
    """The name of a type and its arguments, from the JSON of an annotation."""
    if not isinstance(t, dict):
        return "?", []
    if t.get("node_type") == "Subscript":
        inside = t.get("slice") or {}
        args = inside.get("elts", []) if inside.get("node_type") == "Tuple" else [inside]
        return str(t.get("value", {}).get("id", "?")).lower(), args
    return str(t.get("id", "?")).lower(), []


def _is_merged(t):
    name, args = _parts(t)
    if _is_list(t) and name == "tuple":
        return _is_merged(args[0])
    if isinstance(t, dict) and t.get("node_type") == "BinOp":
        return _is_merged(t.get("left")) or _is_merged(t.get("right"))
    if name == "tuple" and args and _parts(args[-1])[0] == "tuple" and len(_parts(args[-1])[1]) > 1:
        return True
    return any(_is_merged(a) for a in args)


def _is_list(t):
    """Is there a tuple of any length in it? In Lean it is a list, and shows as one."""
    name, args = _parts(t)
    if isinstance(t, dict) and t.get("node_type") == "BinOp":
        return _is_list(t.get("left")) or _is_list(t.get("right"))
    return name == "tuple" and any(a.get("value") in (..., "...", "Ellipsis") and a.get("node_type") in ("Constant", "Ellipsis") for a in args) \
        or any(_is_list(a) for a in args)


def _any_length(item):
    return _of("tuple", item or {}, {"node_type": "Constant", "value": "..."})


def _of(name, *args):
    inside = args[0] if len(args) == 1 else {"node_type": "Tuple", "elts": list(args)}
    return {"node_type": "Subscript", "value": {"node_type": "Name", "id": name}, "slice": inside}


def _item(t):
    name, args = _parts(t)
    return args[0] if args and (_is_list(t) and name == "tuple" or name in ("list", "set", "dict", "frozenset", "deque", "iterable", "sequence", "iterator")) else None


def _bind(target, t, env):
    """What a target of `for` is, from what it is given."""
    if target.get("node_type") == "Name":
        env[target["id"]] = t if _is_list(t) else target.get("_ty") or t
    elif target.get("node_type") in ("Tuple", "List"):
        name, args = _parts(t)
        for x, a in zip(target["elts"], args if name == "tuple" else []):
            _bind(x, a, env)


def _inside(e, env):
    """The names that the `for` of a comprehension binds."""
    env = dict(env)
    for g in e.get("generators") or []:
        _bind(g["target"], _item(_type(g["iter"], env)), env)
    return env


def _type(e, env):
    kind = e.get("node_type")
    if kind == "Starred":
        return _of("list", _item(_type(e["value"], env)) or {})
    if kind in ("ListComp", "SetComp", "GeneratorExp"):
        return _of("list", _type(e["elt"], _inside(e, env)) or {})
    if kind == "DictComp":
        inside = _inside(e, env)
        return _of("dict", _type(e["key"], inside) or {}, _type(e["value"], inside) or {})
    if kind == "BinOp":
        sides = [_type(e[s], env) for s in ("left", "right")]
        return next((t for t in sides if _parts(t)[0] in ("list", "tuple")), None)
    if kind == "Constant":
        return {int: _INT, str: _STR}.get(type(e.get("value")))
    if kind == "Name":
        return env.get(e.get("id"))
    if kind == "Tuple":
        return _of("tuple", *(_type(x, env) or {} for x in e["elts"]))
    if kind in ("List", "Set"):
        return _of("list", next((t for x in e["elts"] if (t := _type(x, env))), {}))
    if kind == "Dict":
        kinds = [next((t for x in e.get(part) or [] if isinstance(x, dict) and (t := _type(x, env))), {}) for part in ("keys", "values")]
        return _of("dict", *kinds)
    if kind == "IfExp":
        return _type(e["body"], env) or _type(e["orelse"], env)
    if kind == "Subscript":
        name, args = _parts(_type(e["value"], env))
        if e["slice"].get("node_type") == "Slice":
            return _of("list", args[0]) if name == "tuple" and args and not _is_list(_type(e["value"], env)) else _type(e["value"], env)
        if name == "tuple" and _is_list(_type(e["value"], env)):
            return args[0]
        if name == "tuple":
            at = e["slice"].get("value")
            return args[at] if isinstance(at, int) and -len(args) <= at < len(args) else None
        return args[-1] if args and name in ("list", "dict", "deque", "defaultdict") else None
    if kind == "Call":
        f, args = e.get("func", {}), [a for a in e.get("args", []) if isinstance(a, dict)]
        if f.get("library_module") == "itertools" and f.get("library_member") in ("combinations", "permutations", "product",
                                                                                  "combinations_with_replacement") and args:
            return _of("list", _any_length(_item(_type(args[0], env))))
        if f.get("node_type") == "Attribute":
            name, inner = _parts(_type(f["value"], env))
            if f.get("attr") in ("partition", "rpartition"):
                return _of("tuple", _STR, _STR, _STR)
            if t := env.get(("method", f.get("attr"))):
                return t
            if name in ("dict", "defaultdict") and len(inner) == 2:
                return {"items": _of("list", _of("tuple", *inner)), "values": _of("list", inner[1]), "keys": _of("list", inner[0]),
                        "get": inner[1], "pop": inner[1], "popitem": _of("tuple", *inner), "copy": _type(f["value"], env)}.get(f.get("attr"))
            return {"pop": _item(_type(f["value"], env)), "popleft": _item(_type(f["value"], env)),
                    "copy": _type(f["value"], env)}.get(f.get("attr"))
        name = f.get("id")
        if name == "tuple" and args:
            return _any_length(_item(_type(args[0], env)))
        if name in ("list", "sorted", "set", "reversed", "iter") and args:
            return _of("list", _item(_type(args[0], env)) or {})
        if name == "enumerate" and args:
            return _of("list", _of("tuple", {"id": "int"}, _item(_type(args[0], env)) or {}))
        if name == "zip" and args:
            return _of("list", _of("tuple", *(_item(_type(a, env)) or {} for a in args)))
        if name == "divmod":
            return _of("tuple", _INT, _INT)
        if name == "pairwise" and args:
            return _of("list", _of("tuple", *[_item(_type(args[0], env)) or {}] * 2))
        if name in ("map", "filter") and len(args) > 1:
            # What it shows is each item: the function may be `str` or `len`.
            return _type(args[1], env)
        if name in ("min", "max", "next") and len(args) == 1:
            return _item(_type(args[0], env))
        return env.get(("call", name))
    return None


def merged(module):
    """The line where a tuple whose last part is a tuple is shown, measured or compared, or `None`. After the inference of types."""
    def bind(node, env):
        if isinstance(node, dict):
            if node.get("node_type") == "arg" and (t := node.get("annotation") or node.get("_ty")):
                env[node.get("arg")] = t
            elif node.get("node_type") == "Name" and node.get("_ty"):
                env[node["id"]] = node["_ty"]
            elif node.get("node_type") == "AnnAssign" and node.get("target", {}).get("node_type") == "Name":
                env[node["target"]["id"]] = node.get("annotation")
            for v in node.values():
                bind(v, env)
        elif isinstance(node, list):
            for v in node:
                bind(v, env)

    targets = set()

    def tuples(t):
        if isinstance(t, dict) and t.get("node_type") in ("Tuple", "List"):
            yield t
            for x in t["elts"]:
                yield from tuples(x)

    def look(node, env):
        if isinstance(node, list):
            return next((x for v in node if (x := look(v, env)) is not None), None)
        if not isinstance(node, dict):
            return None
        kind = node.get("node_type")
        if kind in ("FunctionDef", "AsyncFunctionDef"):
            env = dict(env)
            bind(node, env)
            for f in node.get("body", []):
                if isinstance(f, dict) and f.get("node_type") == "FunctionDef" and f.get("returns"):
                    env[("call", f["name"])] = f["returns"]
        elif kind == "For":
            _bind(node["target"], _item(_type(node["iter"], env)), env)
        elif node.get("generators"):
            env = _inside(node, env)
        elif kind == "Assign" and node.get("target", {}).get("node_type") == "Name":
            t = _type(node["value"], env)
            if not env.get(node["target"]["id"]) or _is_list(t):
                env[node["target"]["id"]] = t
        shown = []
        whole = {"BinOp": ("left", "right"), "For": ("iter",), "comprehension": ("iter",)}.get(kind, ())
        if kind != "BinOp" or node.get("op") in ("add", "mult", "mul"):
            for t in (_type(node[s], env) for s in whole):
                if _parts(t)[0] == "tuple" and (kind == "BinOp" and not _is_list(t) or _is_merged(t)):
                    return node.get("_line") or 0
        if kind == "Subscript" and _is_merged(t := _type(node["value"], env)) and _parts(t)[0] == "tuple" \
                and (node["slice"].get("node_type") == "UnaryOp" or isinstance(at := node["slice"].get("value"), int) and at < 0):
            return node.get("_line") or 0
        targets.update(id(n) for t in [node.get("target"), *(node.get("targets") or [])] for n in tuples(t))
        if kind == "Tuple" and id(node) not in targets and any(x.get("node_type") == "Starred" for x in node["elts"]):
            return node.get("_line") or 0
        if kind == "Call" and node.get("func", {}).get("id") in _SHOWN:
            shown = [a for a in node.get("args", []) if isinstance(a, dict)]
            if node["func"]["id"] in ("len", "hash"):
                shown = [a for a in shown if _parts(_type(a, env))[0] == "tuple"]
        elif kind == "Call" and (node["func"].get("attr") in ("format", "join") or node["func"].get("id") == "map"):
            shown = [a for a in node.get("args", []) if isinstance(a, dict)]
        elif kind == "Raise" and (node.get("exc") or {}).get("node_type") == "Call":
            shown = [a for a in node["exc"].get("args", []) if isinstance(a, dict)]
        elif kind == "FormattedValue":
            shown = [node["value"]]
        elif kind == "Compare":
            shown = [node.get("left") or {}, node.get("right") or {}]
            kinds = [_parts(_type(s, env)) for s in shown]
            if kinds[0][0] == kinds[1][0] and len(kinds[0][1]) == len(kinds[1][1]):
                shown = []
        measured = kind == "Compare" or kind == "Call" and node["func"].get("id") in ("len", "hash", "map")
        if any(_is_merged(_type(s, env)) or not measured and _is_list(_type(s, env)) for s in shown):
            return node.get("_line") or 0
        return next((x for k, v in node.items() if k not in ("_ty", "_bench_ty", "annotation", "returns") and (x := look(v, env)) is not None), None)

    def returned(node, env):
        """The type of the first `return` that has one."""
        if isinstance(node, list):
            return next((t for v in node if (t := returned(v, env))), None)
        if not isinstance(node, dict) or node.get("node_type") in ("FunctionDef", "Lambda", "ClassDef"):
            return None
        if node.get("node_type") == "Return":
            return _type(node.get("value") or {}, env)
        return next((t for v in node.values() if (t := returned(v, env))), None)

    env = {}
    for part in module.get("body", []):
        if part.get("node_type") == "ClassDef":
            for m in part.get("methods") or []:
                if m.get("returns"):
                    env[("method", m.get("name"))] = m["returns"]
        elif part.get("node_type") == "FunctionDef":
            inside = dict(env)
            bind(part, inside)
            env[("call", part["name"])] = part.get("returns") or returned(part["body"], inside)
        else:
            bind(part, env)
    return look(module.get("body", []), env)
