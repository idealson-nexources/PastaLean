"""One name for two things, which Lean would read in silence: a variable that a loop or a branch binds and that is read after it, where Lean has forgotten it
and reads a name around, or a default (`read_after`), and a variable that is a boolean and a number, for `Bool` and `Int` are converted to each other (`two_types`)."""
import ast
import copy

_FUNCTION = (ast.FunctionDef, ast.AsyncFunctionDef)
_SCOPE = (*_FUNCTION, ast.Lambda, ast.ClassDef)
_FOR = (ast.For, ast.AsyncFor)
_COMP = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)


def _own(node):
    """The nodes of a scope, without those of the functions in it."""
    todo = list(node.body) if isinstance(node.body, list) else [node.body]
    while todo:
        n = todo.pop()
        yield n
        if not isinstance(n, _SCOPE):
            todo.extend(ast.iter_child_nodes(n))


def _stored(nodes):
    return {n.id for n in nodes if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}


def _params(f):
    return {a.arg for a in ast.walk(f.args) if isinstance(a, ast.arg)}


def _names(scope):
    """The names that a scope binds, but by its loops and its comprehensions."""
    own = list(_own(scope))
    loops = {id(m) for n in own for g in ([n] if isinstance(n, _FOR) else n.generators if isinstance(n, _COMP) else ()) for m in ast.walk(g.target)}
    found = _stored(n for n in own if id(n) not in loops) | {n.name for n in own if isinstance(n, (*_FUNCTION, ast.ClassDef))}
    return found | {(a.asname or a.name).split(".")[0] for n in own if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}


def _assigned(node):
    """The names that this assigns in the scope where it stands."""
    inner = {id(m) for n in ast.walk(node) for g in getattr(n, "generators", ()) for m in ast.walk(g.target)}
    inner |= {id(m) for n in ast.walk(node) if isinstance(n, _SCOPE) for m in _own(n)}
    return _stored(n for n in ast.walk(node) if id(n) not in inner)


def _reads(node, name):
    """Does this read the `name` of the scope that it stands in?"""
    if isinstance(node, ast.Name):
        return node.id == name and not isinstance(node.ctx, ast.Store)
    if isinstance(node, ast.AugAssign) and isinstance(node.target, ast.Name) and node.target.id == name:
        return True
    if isinstance(node, _COMP) and name in _stored(m for g in node.generators for m in ast.walk(g.target)):
        return _reads(node.generators[0].iter, name)
    if isinstance(node, (*_FUNCTION, ast.Lambda)):
        outer = [*node.args.defaults, *filter(None, node.args.kw_defaults), *getattr(node, "decorator_list", ())]
        again = any(isinstance(n, ast.Nonlocal) and name in n.names for n in _own(node))
        hidden = name in _params(node) or not again and name in _names(node) | _stored(m for n in _own(node) if isinstance(n, _FOR) for m in ast.walk(n.target))
        return any(_reads(n, name) for n in outer) or not hidden and any(_reads(n, name) for n in (node.body if isinstance(node.body, list) else [node.body]))
    return any(_reads(n, name) for n in ast.iter_child_nodes(node))


def _binds(node, name):
    """Does this bind the name otherwise than as a variable that is assigned: an import, a pattern, a handler?"""
    return any(name == (n.asname or n.name).split(".")[0] if isinstance(n, ast.alias) else name in (getattr(n, "name", None), getattr(n, "rest", None))
               for n in ast.walk(node) if isinstance(n, (ast.alias, ast.MatchAs, ast.MatchStar, ast.MatchMapping)))


class _Left(Exception):
    pass


def _flow(body, name, left):
    """Follows the value that a loop leaves in `name`: `left` when it may be there before these statements, `None` where nothing goes on. Raises `_Left` where it is
    read. Gives what holds after, and whether it held after any of the statements."""
    ever = bool(left)

    def join(*states):
        there = [s for s in states if s is not None]
        return any(there) if there else None

    def look(node):
        if left and node is not None and _reads(node, name):
            raise _Left

    def around(loop, target):
        nonlocal left, ever
        entry, first = left, left
        for _ in range(2):
            inside, held = _flow(loop.body, name, False if target else first)
            jumps = {type(n) for n in _own(loop) if isinstance(n, (ast.Break, ast.Continue))}
            first = join(entry, inside, held if ast.Continue in jumps else None)
        left = True if target else join(first, held if ast.Break in jumps else None)
        if loop.orelse:
            left, held = _flow(loop.orelse, name, left)
        ever = ever or held or bool(left)

    for s in body:
        if left is None:
            break
        match s:
            case ast.For() | ast.AsyncFor():
                look(s.iter)
                around(s, name in _stored(ast.walk(s.target)))
            case ast.While():
                look(s.test)
                around(s, False)
                look(s.test)
            case ast.If():
                look(s.test)
                a, b = _flow(s.body, name, left), _flow(s.orelse, name, left)
                left, ever = join(a[0], b[0]), ever or a[1] or b[1]
            case ast.With() | ast.AsyncWith():
                for i in s.items:
                    look(i.context_expr)
                left, held = _flow(s.body, name, left and name not in _stored(m for i in s.items for m in ast.walk(i)))
                ever = ever or held
            case ast.Try() | ast.TryStar():
                a, held = _flow(s.body, name, left)
                hands = [_flow(h.body, name, held and h.name != name) for h in s.handlers]
                b = _flow(s.orelse, name, a)
                left, ever = join(b[0], *(h[0] for h in hands)), ever or held or b[1] or any(h[1] for h in hands)
                left, held = _flow(s.finalbody, name, left if left is not None else None if not s.finalbody else ever)
                ever = ever or held
            case ast.Match():
                look(s.subject)
                for c in s.cases:
                    look(c.pattern)
                    if not _binds(c.pattern, name):
                        look(c.guard)
                cases = [_flow(c.body, name, left and not _binds(c.pattern, name)) for c in s.cases]
                left, ever = join(left, *(c[0] for c in cases)), ever or any(c[1] for c in cases)
            case ast.Return() | ast.Raise():
                look(s)
                left = None
            case ast.Break() | ast.Continue():
                left = None
            case ast.FunctionDef(name=n) | ast.AsyncFunctionDef(name=n) | ast.ClassDef(name=n):
                look(s)
                left = left and n != name
            case _:
                look(s)
                if name in _assigned(s) or isinstance(s, (ast.Import, ast.ImportFrom)) and _binds(s, name) or isinstance(s, ast.Delete) and _reads(s, name):
                    left = False
        ever = ever or bool(left)
    return left, ever


def read_after(tree):
    """The line and the name of a variable that Lean forgets before Python does, and why; or `None`."""
    def loops_of(own):
        return [n for n in own if isinstance(n, _FOR)]

    def look(f, around):
        own = list(_own(f))
        for name in sorted(_stored(m for x in loops_of(own) for m in ast.walk(x.target)) - _params(f)):
            mine = [x for x in loops_of(own) if name in _stored(ast.walk(x.target))]
            targets = {id(m) for x in mine for m in ast.walk(x.target)} | {id(m) for n in own if isinstance(n, _COMP) for g in n.generators for m in ast.walk(g.target)}
            first = min(x.lineno for x in mine)
            # Bound before its loops, it is one variable in Lean too.
            if any(isinstance(n, ast.Name) and n.id == name and isinstance(n.ctx, ast.Store) and id(n) not in targets and n.lineno < first for n in own):
                continue
            try:
                _flow(f.body, name, False)
            except _Left:
                return first, name, "a loop variable that is read after its loop"
            if any(isinstance(n, (*_FUNCTION, ast.Lambda)) and n.lineno < first and _reads(n, name) for n in own):
                return first, name, "a loop variable that a function reads"
        named = [n.name for n in own if isinstance(n, (*_FUNCTION, ast.ClassDef))]
        for n in own:
            if isinstance(n, (*_FUNCTION, ast.ClassDef)) and n not in f.body and (n.name in around or named.count(n.name) > 1):
                return n.lineno, n.name, "defined in a branch, with the name of another"
            if isinstance(n, (ast.Import, ast.ImportFrom)) and n not in f.body:
                for a in n.names:
                    if (name := (a.asname or a.name).split(".")[0]) in around - imported:
                        return n.lineno, name, "imported in a branch, with the name of another"
        return below(f, around | _names(f) | _params(f))

    def below(scope, around):
        for f in _own(scope):
            if isinstance(f, ast.ClassDef):
                fields = {n.attr for n in ast.walk(f) if isinstance(n, ast.Attribute) and isinstance(n.ctx, ast.Store)}
                found = below(f, around | _names(f) | fields)
            else:
                found = look(f, around) if isinstance(f, _FUNCTION) else None
            if found:
                return found
        return None

    top = _names(tree)
    imported = {(a.asname or a.name).split(".")[0] for n in _own(tree) if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
    for part in tree.body:
        if not isinstance(part, _SCOPE):
            for name in sorted(_stored(m for x in loops_of([part, *_own(ast.Module([part], []))]) for m in ast.walk(x.target))):
                elsewhere = name in _names(ast.Module([p for p in tree.body if p is not part], []))
                loop = next(x for x in _own(ast.Module([part], [])) if isinstance(x, _FOR) and name in _stored(ast.walk(x.target)))
                try:
                    if elsewhere or name not in top:
                        _flow([part, *tree.body[tree.body.index(part) + 1:]], name, False)
                except _Left:
                    return loop.lineno, name, "a loop variable that is read after its loop"
                if elsewhere and any(isinstance(f, (*_FUNCTION, ast.ClassDef)) and _reads(f, name) for f in tree.body):
                    return loop.lineno, name, "a variable of the module that a loop binds again, and that a function reads"
    return below(tree, top)


_NUMBER = ("int", "float")
_BITS = ("and", "or", "xor", "bitand", "bitor", "bitxor")


def _type(t):
    return t.get("id") if isinstance(t, dict) and t.get("node_type") == "Name" else None


def _nodes(v, into=False):
    """The nodes of a tree, without those of the functions in it."""
    if isinstance(v, dict):
        yield v
        for k, x in v.items():
            if not k.startswith("_"):
                yield from _nodes(x, into)
    elif isinstance(v, list):
        for x in v:
            if into or not (isinstance(x, dict) and x.get("node_type") in ("FunctionDef", "ClassDef")):
                yield from _nodes(x, into)


class _Seen:
    """Is a variable read where `True` is not 1: elsewhere than in a test, an operation on numbers, a comparison, the index of a list? `functions`: those of the
    module, which may be given it; `kinds`: the types that each name has."""

    def __init__(self, module):
        # Every name that something binds, once for each time: a function, or `sum`, is what it seems when nothing else has its name.
        every = list(_nodes(module, True))
        # Functions, classes, imports, handlers and patterns; and what `with` binds.
        others = [n.get("asname") or n["name"] for n in every if isinstance(n.get("name"), str)] + [_named(t) for n in every for t in _nodes(n.get("optional_vars"))]
        bound = others + [n["arg"] for n in every if n.get("node_type") == "arg"] + [_named(t) for n in every for t in _nodes(n.get("target"))]
        self.taken = {*bound, "int", "bool", "float", "range", "abs", "sum", "min", "max"} if "*" in bound else set(bound)
        self.functions = {n["name"]: n for n in module.get("body", ()) if n.get("node_type") == "FunctionDef" and bound.count(n["name"]) == 1 and "*" not in bound
                          and not n.get("decorator_list")}
        self.open = set()
        # A name whose type is not known somewhere is not known: the module's own have theirs in `__asked_module`, or nowhere.
        body = module.get("body", ())
        self.kinds = {name: {None} for name in others}
        asked = "__asked_module" in self.functions
        for n in _nodes([n for n in body if not asked or n.get("node_type") in ("FunctionDef", "ClassDef")], True):
            if n.get("node_type") == "arg":
                self.kinds.setdefault(n.get("arg"), set()).add(_kind(n.get("annotation")))
            stores = n.get("node_type") not in ("AugAssign", "Delete") and [n.get("target")]
            for t in stores or ():
                if isinstance(t, dict) and t.get("node_type") in ("Tuple", "List", "Starred"):
                    stores += t.get("elts") or [t.get("value")]
                elif _named(t):
                    self.kinds.setdefault(_named(t), set()).add(_kind(t.get("_ty")))

    def by_place(self, v):
        """Is what is indexed a list, a tuple or a text, where the index is a place and not a key?"""
        if v.get("node_type") in ("List", "Tuple", "ListComp", "JoinedStr") or v.get("node_type") == "Constant" and isinstance(v.get("value"), str):
            return True
        return self.kinds.get(_named(v), {None}) <= {"list", "tuple", "str"}

    def given(self, call, name):
        """Does a function of the module show the argument that is this variable?"""
        f, args = self.functions.get(_named(call.get("func"))), call.get("args") or []
        params = [a.get("arg") for a in ((f or {}).get("args") or {}).get("args") or []]
        if not f or f["args"].get("posonlyargs") or f["args"].get("vararg") or call.get("keywords") or len(args) > len(params) or (f["name"], name) in self.open:
            return True
        self.open.add((f["name"], name))
        shown = any(self(f["body"], p) if _named(a) == name else self(a, name) for a, p in zip(args, params))
        self.open.discard((f["name"], name))
        return shown

    def __call__(self, v, name, test=False):
        if isinstance(v, list):
            return any(self(x, name) for x in v)
        if not isinstance(v, dict):
            return False
        kind, op = v.get("node_type"), v.get("op")
        if kind == "FunctionDef" and any(name in (_named(n.get("target")), n.get("arg")) for n in _nodes(v.get("args"))) | any(
                _named(n.get("target")) == name for n in _nodes(v.get("body"))):
            return False
        if kind == "Name":
            return v.get("id") == name and not test
        if kind == "Call" and _named(v.get("func")) in self.functions:
            return self.given(v, name)
        # `min(a, b)` is `min([a, b])` in the tree; what it gives may be `a` itself.
        if kind == "Call" and _named(v.get("func")) in {"sum", "min", "max"} - self.taken and (test or _named(v["func"]) == "sum") and len(v.get("args") or []) == 1 and v["args"][0].get("node_type") in ("List", "Tuple"):
            return any(self(x, name, True) for x in v["args"][0].get("elts", ()))
        for k, x in v.items():
            if k.startswith("_") or k == "target" and _named(x):
                continue
            calm = (kind in ("If", "While", "IfExp", "Assert") and k == "test" or kind == "UnaryOp" or kind == "BoolOp" and test or kind == "BinOp" and op not in _BITS
                    or kind == "Compare" and op not in ("is", "is_not", "isnot") or kind == "AugAssign" and k == "value" and op not in _BITS
                    or k == "ifs" or kind == "Slice" or kind == "Range" and k == "args" and "range" not in self.taken or kind == "Subscript" and k == "slice" and self.by_place(v.get("value") or {})
                    or kind == "Assign" and k == "value" and _named(v.get("target")) == name and isinstance(x, dict) and x.get("node_type") == "BoolOp"
                    or kind == "Call" and k == "args" and (_named(v.get("func")) in {"int", "bool", "float", "range", "abs"} - self.taken))
            if any(self(y, name, calm) for y in (x if isinstance(x, list) else [x])):
                return True
        return False


def _kind(t):
    """The name of a type without its arguments."""
    return str(_named(t.get("value") if t.get("node_type") == "Subscript" else t)).lower() if isinstance(t, dict) else None


def _named(v):
    return v.get("id") if isinstance(v, dict) and v.get("node_type") == "Name" else None


def _parts(v):
    """The values that an expression may be."""
    match v:
        case {"node_type": "IfExp", "body": a, "orelse": b}:
            return _parts(a) + _parts(b)
        case {"node_type": "BoolOp", "values": values} if not v.get("_chain"):
            return [p for x in values for p in _parts(x)]
    return [v]


def two_types(module, infer):
    """The line and the name of a variable that is a boolean and a number, and is seen; or `None`. `infer` gives a module with its types: the values that
    are given to a variable of numbers are asked for, each as a variable of its own."""
    # The inference says nothing of what stands in the module: it is given this as a function too.
    apart = [n for n in module.get("body", ()) if n.get("node_type") in ("Assign", "AugAssign", "For", "If", "While", "Try", "With", "Expr")]
    twice = [_named(n.get("target")) for n in _nodes(apart) if n.get("node_type") in ("Assign", "AugAssign", "For")]
    if any(twice.count(name) > 1 for name in twice if name):
        whole = {"node_type": "FunctionDef", "name": "__asked_module", "body": copy.deepcopy(apart), "decorator_list": [], "returns": None, "type_params": [],
                 "args": {"node_type": "arguments", "args": [], "defaults": [], "kw_defaults": [], "kwarg": None, "kwonlyargs": [], "posonlyargs": [], "vararg": None}}
        module = infer({**module, "body": [*module["body"], whole]})
    seen = _Seen(module)
    asked = []  # line, name, the statement, a value or what a loop goes through

    def look(scope, all_of_it):
        own = [n for s in scope.get("body", ()) if s.get("node_type") not in ("FunctionDef", "ClassDef") for n in _nodes(s)]
        params = {a["arg"]: _type(a.get("annotation")) for a in _nodes((scope.get("args") or {}).get("args") or []) if "arg" in a} if "args" in scope else {}
        numbers = {_named(n["target"]) for n in own if n.get("node_type") == "Assign" and n["target"] and any(
            isinstance(v, dict) and type(v.get("value")) in (int, float) and v.get("node_type") == "Constant" for v in _parts(n.get("value")))}
        # What gives a name its first value without being asked for: a parameter with no type, a part of a tuple.
        unsaid = {a["arg"] for a in _nodes((scope.get("args") or {}).get("args") or []) if "arg" in a and not a.get("annotation")} if "args" in scope else set()
        unsaid |= {_named(t) for n in own if n.get("target") and not _named(n["target"]) for t in _nodes(n["target"])}
        for n in own:
            kind, target = n.get("node_type"), n.get("target")
            if kind not in ("Assign", "AnnAssign", "AugAssign", "For"):
                continue
            pairs = {}
            if target.get("node_type") in ("Tuple", "List") and isinstance(n.get("value"), dict) and n["value"].get("node_type") in ("Tuple", "List"):
                pairs = {id(a): b for a, b in zip(target.get("elts", ()), n["value"].get("elts", ()))}
            for t in _nodes(target):
                name = _named(t)
                # A variable without a type may have a `float`; it matters when one of its values is a constant that is a number.
                if not name or not (_type(t.get("_ty")) in _NUMBER or not t.get("_ty") and name in numbers):
                    continue
                if params.get(name) == "bool":
                    return t.get("_line"), name
                if (t is target or id(t) in pairs) and (kind != "AugAssign" or n.get("op") in _BITS and name in unsaid) and seen(all_of_it, name):
                    loop = kind == "For"
                    for v in [n["iter"]] if loop else _parts(pairs.get(id(t), n.get("value"))):
                        if v and not (v.get("node_type") == "Constant" and not isinstance(v.get("value"), bool)):
                            asked.append((t.get("_line"), name, n, v, loop))
        return None

    for f in _nodes(module, True):
        if f.get("node_type") == "FunctionDef" and (found := look(f, module["body"] if f["name"] == "__asked_module" else f.get("body"))):
            return found
    if not asked:
        return None
    before = {}
    for i, (_, _, n, v, loop) in enumerate(asked):
        target = {"node_type": "Name", "id": f"__asked_{i}"}
        before.setdefault(id(n), []).append(
            {"node_type": "For", "target": target, "iter": v, "body": [{"node_type": "Pass"}], "orelse": []} if loop else {"node_type": "Assign", "target": target, "value": v})

    def with_questions(v):
        if isinstance(v, dict):
            return {k: with_questions(x) for k, x in v.items()}
        if isinstance(v, list):
            return [y for x in v for y in (*copy.deepcopy(before.get(id(x), [])), with_questions(x))]
        return v
    answers = {n["id"]: _type(n.get("_ty")) for n in _nodes(infer(with_questions(module)), True) if str(_named(n)).startswith("__asked_") and n.get("_ty")}
    return next((q[:2] for i, q in enumerate(asked) if answers.get(f"__asked_{i}") == "bool"), None)
