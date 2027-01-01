"""One name for two things, which Lean would read in silence: a variable that a loop or a branch binds and that is read after it, where Lean has forgotten it
and reads a name around, or a default (`read_after`), a variable that a function keeps and that has another value after, for Lean keeps the value (`kept_then_changed`), and a variable that is a boolean and a
number, for `Bool` and `Int` are converted to each other (`two_types`)."""
import ast
import copy

_FUNCTION = (ast.FunctionDef, ast.AsyncFunctionDef)
_SCOPE = (*_FUNCTION, ast.Lambda, ast.ClassDef)
_FOR = (ast.For, ast.AsyncFor)
_COMP = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
_BLOCKS = (ast.For, ast.AsyncFor, ast.While, ast.If, ast.With, ast.AsyncWith, ast.Try, ast.TryStar, ast.Match)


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


def _flow(body, name, left, branch=None):
    """Follows the value that a loop leaves in `name`: `left` when it may be there before these statements, `None` where nothing goes on. Raises `_Left` where it is
    read. Gives what holds after, and whether it held after any of the statements. `branch`: an import, whose name Lean forgets at the end of the block that has it."""
    ever = bool(left)
    here = any(s is branch for s in body)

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
            inside, held = _flow(loop.body, name, False if target else first, branch)
            jumps = {type(n) for n in _own(loop) if isinstance(n, (ast.Break, ast.Continue))}
            first = join(entry, inside, held if ast.Continue in jumps else None)
        left = True if target else join(first, held if ast.Break in jumps else None)
        if loop.orelse:
            left, held = _flow(loop.orelse, name, left, branch)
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
                a, b = _flow(s.body, name, left, branch), _flow(s.orelse, name, left, branch)
                left, ever = join(a[0], b[0]), ever or a[1] or b[1]
            case ast.With() | ast.AsyncWith():
                for i in s.items:
                    look(i.context_expr)
                left, held = _flow(s.body, name, left and name not in _stored(m for i in s.items for m in ast.walk(i)), branch)
                ever = ever or held
            case ast.Try() | ast.TryStar():
                a, held = _flow(s.body, name, left, branch)
                hands = [_flow(h.body, name, held and h.name != name, branch) for h in s.handlers]
                b = _flow(s.orelse, name, a, branch)
                left, ever = join(b[0], *(h[0] for h in hands)), ever or held or b[1] or any(h[1] for h in hands)
                left, held = _flow(s.finalbody, name, left if left is not None else None if not s.finalbody else ever, branch)
                ever = ever or held
            case ast.Match():
                look(s.subject)
                for c in s.cases:
                    look(c.pattern)
                    if not _binds(c.pattern, name):
                        look(c.guard)
                cases = [_flow(c.body, name, left and not _binds(c.pattern, name), branch) for c in s.cases]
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
                ever = ever or s is branch
        ever = ever or bool(left)
    return left if left is None or not here else True, ever


def read_after(tree):
    """The line and the name of a variable that Lean forgets before Python does, and why; or `None`."""
    def loops_of(own):
        return [n for n in own if isinstance(n, _FOR)]

    def branches(f, around):
        """An import in a branch that is read after it, or one that gives a name again after a function that reads it."""
        own = list(_own(f))
        named = [(n, (a.asname or a.name).split(".")[0], (getattr(n, "module", None), getattr(n, "level", 0), a.name)) for n in own if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names]
        rest = _names(ast.Module([n for n in own if isinstance(n, ast.stmt) and not isinstance(n, (ast.Import, ast.ImportFrom, *_BLOCKS))], []))
        for n, name, what in named:
            if name not in rest and everywhere[name] == {what} and name not in around - imported or name not in rest | around and [x for _, x, _ in named].count(name) < 2:
                continue
            functions = [g for g in own if isinstance(g, (*_FUNCTION, ast.ClassDef, ast.Lambda)) and _reads(g, name)]
            if any(g.lineno < n.lineno for g in functions):
                return n.lineno, name, "imported after a function that reads another thing of this name"
            if n not in f.body:
                try:
                    _flow(f.body, name, False, n)
                except _Left:
                    return n.lineno, name, "imported in a branch, with the name of another, and read after"
        return None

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
        if found := branches(f, around | _params(f)):
            return found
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
    everywhere = {}
    for n in ast.walk(tree):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            for a in n.names:
                everywhere.setdefault((a.asname or a.name).split(".")[0], set()).add((getattr(n, "module", None), getattr(n, "level", 0), a.name))
    if found := branches(tree, set()):
        return found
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


class _Steps:
    """What a scope does, in steps: what each evaluates (`parts`), and those that may follow it (`after`)."""

    def __init__(self, body):
        self.parts, self.after = [], []
        self.block(body, set(), None)

    def step(self, before, *parts):
        self.parts.append([p for p in parts if p is not None])
        self.after.append(set())
        for b in before:
            self.after[b].add(len(self.parts) - 1)
        return {len(self.parts) - 1}

    def block(self, body, before, loop):
        for s in body:
            before = self.statement(s, before, loop)
        return before

    def statement(self, s, before, loop):
        def whole(target, source):
            return ast.copy_location(ast.Assign([target], source), s)

        match s:
            case ast.For() | ast.AsyncFor():
                it = f"for {len(self.parts)}"
                before = self.step(before, whole(ast.Name(it, ast.Store()), s.iter))
                turn = self.step(before, ast.copy_location(ast.Call(ast.Name("next", ast.Load()), [ast.Name(it, ast.Load())], []), s))
                breaks, again = set(), set()
                again |= self.block(s.body, self.step(turn, whole(s.target, ast.Constant(None))), (breaks, again))
                for b in again:
                    self.after[b] |= turn
                return self.block(s.orelse, turn, loop) | breaks
            case ast.While():
                turn = self.step(before, s.test)
                breaks, again = set(), set()
                again |= self.block(s.body, turn, (breaks, again))
                for b in again:
                    self.after[b] |= turn
                return self.block(s.orelse, turn, loop) | breaks
            case ast.If():
                test = self.step(before, s.test)
                return self.block(s.body, test, loop) | self.block(s.orelse, test, loop)
            case ast.With() | ast.AsyncWith():
                return self.block(s.body, self.step(before, *(whole(i.optional_vars or ast.Name("_", ast.Store()), i.context_expr) for i in s.items)), loop)
            case ast.Try() | ast.TryStar():
                first = len(self.parts)
                ends = self.block(s.body, before, loop)
                inside = before | set(range(first, len(self.parts)))
                ends = self.block(s.orelse, ends, loop)
                for h in s.handlers:
                    ends |= self.block(h.body, self.step(inside, whole(ast.Name(h.name or "_", ast.Store()), ast.Constant(None))), loop)
                return self.block(s.finalbody, ends | set(range(first, len(self.parts))), loop) if s.finalbody else ends
            case ast.Match():
                ends = subject = self.step(before, s.subject)
                for c in s.cases:
                    ends = ends | self.block(c.body, self.step(subject, c.pattern, c.guard), loop)
                return ends
            case ast.Return() | ast.Raise():
                self.step(before, s)
                return set()
            case ast.Break() | ast.Continue():
                if loop:
                    loop[isinstance(s, ast.Continue)].update(before)
                return set()
        return self.step(before, s)


#: What goes through an iterator, or calls a function, before it gives its answer; and what gives an iterator that will.
_NOW = {"list", "tuple", "set", "frozenset", "dict", "sum", "any", "all", "max", "min", "sorted", "next", "len", "Counter", "deque", "reduce", "fsum", "prod", "join", "sort", "extend", "update", "print",
        "All", "Any", "Exists", "Forall"}
_LATER = {"map", "filter", "zip", "enumerate", "iter", "reversed", "cmp_to_key", "takewhile", "dropwhile", "accumulate", "chain", "from_iterable", "islice", "starmap", "filterfalse", "groupby",
          "cycle", "zip_longest", "pairwise", "batched", "compress", "product", "permutations", "combinations", "partial"}
_NOW |= {"bisect", "bisect_left", "bisect_right", "insort", "insort_left", "insort_right", "nlargest", "nsmallest", "sub", "mean", "fmean", "median", "asyncio.run"}
_CHANGE = {"append", "appendleft", "add", "insert", "extend", "update", "pop", "popleft", "popitem", "remove", "discard", "clear", "sort", "reverse", "setdefault"}
#: Functions of the library that change their first argument.
_CHANGE_FIRST = {"heappush", "heappop", "heapify", "heapreplace", "heappushpop", "insort", "insort_left", "insort_right", "shuffle"}


def _root(node):
    """The variable of `a.b[c]`."""
    while isinstance(node, (ast.Attribute, ast.Subscript, ast.Starred)):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


class _Functions:
    """The functions and methods of a program, and what each does with what it is given."""

    def __init__(self, tree):
        self.named, self.methods, self.inits = {}, {}, {}
        for c in ast.walk(tree):
            inside = isinstance(c, ast.ClassDef)
            for f in ast.iter_child_nodes(c):
                if isinstance(f, _FUNCTION):
                    (self.methods if inside else self.named).setdefault(f.name, []).append(f)
            if inside:
                self.inits[c.name] = [f for f in c.body if isinstance(f, _FUNCTION) and f.name == "__init__"]
        for c in ast.walk(tree):  # A function in an `if` or a loop is not a child of the function around it.
            for block in ("body", "orelse", "finalbody"):
                for f in getattr(c, block, None) or () if not isinstance(c, (ast.ClassDef, ast.Lambda, ast.IfExp)) else ():
                    if isinstance(f, _FUNCTION) and f not in self.named.get(f.name, ()):
                        self.named.setdefault(f.name, []).append(f)
        self.parents = {id(c): n for n in ast.walk(tree) for c in ast.iter_child_nodes(n)}
        other = {(a.asname or a.name).split(".")[0] for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
        #: Names of variables only: what they hold is called, or is unknown.
        self.variables = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)} | {a.arg for a in ast.walk(tree) if isinstance(a, ast.arg)}
        self.variables -= {*self.named, *self.inits, *other}
        self.open = set()

    def called(self, func):
        """The functions that this may call, each with its parameters that are for the arguments."""
        name = func.id if isinstance(func, ast.Name) else getattr(func, "attr", None)
        found = self.named.get(name, []) or self.inits.get(name, []) if isinstance(func, ast.Name) else self.methods.get(name, [])
        for f in found:
            params = [a.arg for a in (*f.args.posonlyargs, *f.args.args)]
            yield f, params[1:] if isinstance(func, ast.Attribute) and params[:1] in (["self"], ["cls"]) or name in self.inits and isinstance(func, ast.Name) else params

    def given(self, call, node):
        """For each function that this may call, the parameter that gets `node`, or `None`."""
        for f, params in self.called(call.func):
            place = next((i for i, a in enumerate(call.args) if a is node), None)
            word = next((k.arg for k in call.keywords if k.value is node or k is node), None) if place is None else params[place] if place < len(params) else None
            yield f, None if any(isinstance(a, ast.Starred) for a in call.args) else word

    def changes(self, f, name):
        """Does the function change the object that this parameter names?"""
        if (key := ("changes", id(f), name)) in self.open or name in {n.id for n in _own(f) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}:
            return False
        self.open.add(key)
        try:
            return any(name in set(self.changed(s)) for s in f.body)
        finally:
            self.open.discard(key)

    def changed(self, part):
        """The variables whose object this changes: by value, a function that Lean keeps does not see it."""
        for n in [part, *_own(ast.Module([part], []))]:
            if isinstance(n, (ast.Attribute, ast.Subscript)) and isinstance(n.ctx, (ast.Store, ast.Del)):
                yield _root(n)
            if not isinstance(n, ast.Call):
                continue
            word = n.func.id if isinstance(n.func, ast.Name) else getattr(n.func, "attr", None)
            known = list(self.called(n.func))
            if isinstance(n.func, ast.Attribute) and (any(f.args.args and f.args.args[0].arg == "self" and self.changes(f, "self") for f, _ in known) if known else word in _CHANGE):
                yield _root(n.func)
            if not known and word in _CHANGE_FIRST and n.args:
                yield _root(n.args[0])
            for a in [*n.args, *(k.value for k in n.keywords)] if known else ():
                if any(name and self.changes(f, name) for f, name in self.given(n, a)):
                    yield _root(a)

    def fate(self, f, name):
        """What the function does with what this parameter or variable is: uses it `now` only, gives it `back` in what it returns, or has it `kept`."""
        if (key := ("fate", id(f), name)) in self.open:
            return "now"
        self.open.add(key)
        try:
            ends = {self.end(f, n) for n in ast.walk(f) if isinstance(n, ast.Name) and n.id == name and isinstance(n.ctx, ast.Load)}
        finally:
            self.open.discard(key)
        if any(isinstance(n, (ast.Yield, ast.YieldFrom)) for n in _own(f)) and ends:
            ends.add("back")
        return next((e for e in ("kept", "back") if e in ends), "now")

    def end(self, f, node):
        """The same for one place of `f`; what is read in a function or an iterator inside ends as that one does."""
        up = self.parents.get(id(node))
        while up is not None and up is not f and not isinstance(up, (*_FUNCTION, ast.Lambda, ast.GeneratorExp)):
            up = self.parents.get(id(up))
        kind, other = self.how(node, self.parents)
        here = {"now": "now", "return": "back"}.get(kind, "kept") if kind != "named" else self.fate(f, other)
        if up is f or up is None:
            return here
        if isinstance(up, _FUNCTION):
            around = self.fate(f, up.name)
        else:
            around = self.end(f, up)
        return around if here == "now" else "kept"

    def how(self, node, parents, captured=()):
        """What becomes of a function or an iterator: used `now`, `named`, given by a `return`, or `kept` somewhere; `turns`: kept with the variable of a comprehension."""
        while True:
            p = parents.get(id(node))
            match p:
                case ast.Call(func=f) if f is node:
                    if not (isinstance(f, ast.Name) and any(isinstance(n, (ast.Yield, ast.YieldFrom)) for g in self.named.get(f.id, ()) for n in _own(g))):
                        return "now", None
                    node = p  # It runs when what it gives is gone through.
                case ast.Call(func=f):
                    name = f.id if isinstance(f, ast.Name) else getattr(f, "attr", None)
                    ends = {"kept" if word is None else self.fate(g, word) for g, word in self.given(p, node)}
                    if not ends:
                        ends = {"back" if name in _LATER else "now" if name in _NOW or name in self.variables and isinstance(f, ast.Name) or not isinstance(f, (ast.Name, ast.Attribute)) else "kept"}
                    if "kept" in ends:
                        return "kept", None
                    if "back" not in ends:
                        return "now", None
                    node = p
                case ast.keyword():
                    up = parents.get(id(p))
                    if isinstance(up, ast.Call):
                        parents = {**parents, id(node): up}
                        continue
                    return "kept", None
                case ast.IfExp(test=t) if t is not node:
                    node = p
                case ast.BoolOp():
                    node = p
                case ast.comprehension(iter=i) if i is node:
                    comp = parents[id(p)]
                    if not isinstance(comp, ast.GeneratorExp):
                        return "now", None
                    node = comp
                case ast.ListComp() | ast.SetComp() | ast.DictComp() | ast.GeneratorExp():
                    if captured & _stored(m for g in p.generators for m in ast.walk(g.target)):
                        up = parents.get(id(p))
                        if not (isinstance(p, ast.GeneratorExp) and (isinstance(up, ast.comprehension) or isinstance(up, ast.Assign) and isinstance(up.targets[0], ast.Name) and " " in up.targets[0].id)):
                            return "turns", None
                    return "kept", None
                case ast.Assign(targets=[ast.Tuple() | ast.List()]) if isinstance(node, ast.GeneratorExp):
                    return "now", None
                case ast.Assign(targets=[ast.Name(name)]) | ast.AnnAssign(target=ast.Name(name)):
                    return "named", name
                case ast.Return():
                    return "return", None
                case ast.For() | ast.AsyncFor() | ast.UnaryOp() | ast.FormattedValue() | ast.Assert() | ast.YieldFrom() | ast.Expr() | ast.Compare() | ast.Starred() | ast.Subscript() | ast.Attribute() | ast.If() | ast.While() | ast.IfExp() | None:
                    return "now", None
                case _:
                    return "kept", None


def _later(node, name):
    """Does a function read the `name` around it when it is called, or an iterator when it goes on?"""
    if isinstance(node, ast.GeneratorExp):
        first = node.generators[0]
        rest = ast.ListComp(node.elt, [ast.comprehension(first.target, ast.List([], ast.Load()), first.ifs, 0), *node.generators[1:]])
        return _reads(rest, name) or any(_reads(x, name) for x in (node.elt, *first.ifs)) and name not in _stored(m for g in node.generators for m in ast.walk(g.target))
    bare = copy.copy(node)
    bare.decorator_list = []
    bare.args = ast.arguments(posonlyargs=[], args=[ast.arg(p) for p in sorted(_params(node))], vararg=None, kwonlyargs=[], kw_defaults=[], kwarg=None, defaults=[])
    return _reads(bare, name)


def _gone_through(n):
    """The lists, by their names, that an iterator goes through as they are when it is used."""
    if isinstance(n, ast.GeneratorExp):
        given = [n.generators[0].iter]
    elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("map", "filter", "zip", "enumerate", "iter", "reversed"):
        given = n.args
    else:
        return []
    return [a.id for a in given if isinstance(a, ast.Name)]


def kept_then_changed(tree, heap):
    """The line and the name of a variable that a function or an iterator reads when it is used, after it was given another value; or `None`."""
    functions = _Functions(tree)

    for scope in [tree, *(n for n in ast.walk(tree) if isinstance(n, _FUNCTION))]:
        own = list(_own(scope))
        inner = {n.name: n for n in own if isinstance(n, _FUNCTION)}
        if not inner and not any(isinstance(n, (ast.Lambda, ast.GeneratorExp)) or _gone_through(n) for n in own):
            continue
        steps = _Steps(scope.body)
        outer = {name: {x for n in ast.walk(f) if isinstance(n, (ast.Nonlocal, ast.Global)) for x in n.names} for name, f in inner.items()}
        gives, parents, sites, moved, bound, over = [], {}, [], [], [], []
        for i, parts in enumerate(steps.parts):
            moved.append({x for p in parts for x in functions.changed(p)} if not heap else set())
            bound.append({x for p in parts for x in _assigned(p)})
            gives.append(bound[-1] | {n.name for p in parts for n in ast.walk(p) if isinstance(n, (ast.MatchAs, ast.MatchStar)) and n.name}
                         | moved[-1]
                         | {x for h, names in outer.items() if names and any(_reads(p, h) for p in parts if p is not inner[h]) for x in names})
            for p in parts:
                if isinstance(p, (*_FUNCTION, ast.ClassDef)):
                    continue
                nodes = [p, *_own(ast.Module([p], []))]
                parents.update((id(c), n) for n in nodes if not isinstance(n, ast.Lambda) for c in ast.iter_child_nodes(n))
                over += [(i, n, x) for n in nodes for x in _gone_through(n)] if not heap else []
                sites += [(i, n) for n in nodes if isinstance(n, (ast.Lambda, ast.GeneratorExp)) or isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load) and n.id in inner]
        names = set().union(*gives) - {None, "_"}

        def reached(starts):
            todo, seen = list(starts), set()
            while todo:
                if (i := todo.pop()) not in seen:
                    seen.add(i)
                    todo += steps.after[i]
            return seen

        def grown(i, held, name):
            """May the list `name` change between the step `i`, where the iterator `held` begins, and a use of it? By value, Lean has the list as it was."""
            todo, seen = [(j, False) for j in steps.after[i]], set()
            while todo:
                j, stale = state = todo.pop()
                if state in seen:
                    continue
                seen.add(state)
                if stale and any(_reads(p, held) for p in steps.parts[j]):
                    return True
                if held not in gives[j] and (stale or name not in bound[j]):
                    todo += [(k, stale or name in moved[j]) for k in steps.after[j]]
            return False

        def wrong(i, kind, held, name):
            """May `name` be given another value between the step `i` and a use of what is kept there?"""
            if kind in ("kept", "return"):
                return any(name in gives[j] for j in {i} | reached(steps.after[i]))
            if kind != "named":
                return False
            todo, seen = [(j, name in gives[i]) for j in steps.after[i]], set()
            while todo:
                j, stale = state = todo.pop()
                if state in seen:
                    continue
                seen.add(state)
                for p in steps.parts[j]:
                    if not _reads(p, held):
                        continue
                    if stale:
                        return True
                    direct = [n for n in [p, *_own(ast.Module([p], []))] if isinstance(n, ast.Name) and n.id == held and isinstance(n.ctx, ast.Load)]
                    if isinstance(p, _SCOPE) or not direct or any(isinstance(n, ast.Lambda) and _reads(n, held) for n in _own(ast.Module([p], []))):
                        if wrong(j, "kept", None, name):
                            return True
                    for n in direct:
                        kind, other = functions.how(n, parents)
                        if kind != "now" and (j, other) not in using:
                            using.add((j, other))
                            if wrong(j, kind, other, name):
                                return True
                if held not in gives[j]:
                    todo += [(k, stale or name in gives[j]) for k in steps.after[j]]
            return False

        for i, n, x in over:
            kind, held = functions.how(n, parents)
            if kind == "named" and " " not in held and grown(i, held, x):
                return n.lineno, x, "gone through by an iterator, and changed before the iterator is used"
        for i, n in sites:
            f = inner[n.id] if isinstance(n, ast.Name) else n
            turns = {x for g in own if isinstance(g, _COMP) for x in _stored(m for c in g.generators for m in ast.walk(c.target))}
            captured = {x for x in names | turns if _later(f, x)}
            kind, held = functions.how(n, parents, captured)
            if kind == "turns":
                return n.lineno, min(captured & turns), "a variable of a comprehension, which a function keeps"
            using = set()
            for name in sorted(captured):
                if wrong(i, kind, held, name):
                    return n.lineno, name, "kept by a function or an iterator, and changed before it is used"
    return None


def _less_than_asked(tree):
    """The line of a call of a `lambda` without all its arguments, those with a default: Lean would take it for a function of the others."""
    given = {}
    for n in ast.walk(tree):
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name):
            given.setdefault(n.targets[0].id, []).append(n.value)
    for n in ast.walk(tree):
        if not isinstance(n, ast.Call) or any(isinstance(a, ast.Starred) for a in n.args) or any(k.arg is None for k in n.keywords):
            continue
        if not n.args and not n.keywords:
            continue  # With a name, Lean calls it with all its defaults; without one, `called_with_nothing` sees it.
        for f in [n.func] if isinstance(n.func, ast.Lambda) else given.get(n.func.id, ()) if isinstance(n.func, ast.Name) else ():
            if isinstance(f, ast.Lambda) and (f.args.defaults or any(f.args.kw_defaults)) and len(n.args) + len(n.keywords) < len([*f.args.posonlyargs, *f.args.args, *f.args.kwonlyargs]):
                return n.lineno
    return None


def called_with_nothing(tree):
    """The line of a call with no argument of what has no name, or with less than a `lambda` has, which Lean would take for a function; or `None`."""
    if line := _less_than_asked(tree):
        return line
    types = {n.name for n in ast.walk(tree) if isinstance(n, ast.ClassDef)} | {(a.asname or a.name) for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names}
    types |= {"list", "dict", "set", "tuple", "frozenset"}
    return next((n.lineno for n in ast.walk(tree) if isinstance(n, ast.Call) and not n.args and not n.keywords and isinstance(n.func, (ast.Lambda, ast.Subscript, ast.IfExp, ast.BoolOp))
                 and not (isinstance(n.func, ast.Subscript) and _root(n.func) in types)), None)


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


def _plainly(v):
    """A value of the same type, said so that the inference has an answer: two booleans and `^` give a boolean, `next(iter(xs))` is an item."""
    match v:
        case {"node_type": "BinOp", "op": op, "left": a, "right": b} if op in _BITS:
            return {"node_type": "BoolOp", "op": "and", "values": [_plainly(a), _plainly(b)]}
        case {"node_type": "Call", "func": {"node_type": "Name", "id": "iter"}, "args": [xs]}:
            return _plainly(xs)
        case {"node_type": "Call", "func": {"node_type": "Name", "id": "next" | "__pl_first"}, "args": [xs, *_]}:
            return {"node_type": "Subscript", "value": _plainly(xs), "slice": {"node_type": "Constant", "value": 0}}
    return v


def _with_shown(v, chosen):
    """The tree, with `__shown` for the nodes that are `chosen`."""
    if isinstance(v, dict):
        return {"node_type": "Name", "id": "__shown"} if chosen(v) else {k: _with_shown(x, chosen) for k, x in v.items()}
    return [_with_shown(x, chosen) for x in v] if isinstance(v, list) else v


class _Values:
    """Booleans that are given where a number is expected, and other values of two types: what to ask the inference, and what is wrong by its answers."""

    def __init__(self, module, seen):
        self.module, self.seen, self.open = module, seen, set()
        self.functions = [f for f in _nodes(module, True) if f.get("node_type") == "FunctionDef" and f["name"] != "__asked_module"]
        self.scopes = [f["body"] for f in self.functions] + [[n for n in module.get("body", ()) if n.get("node_type") not in ("FunctionDef", "ClassDef")]]
        names = [f["name"] for f in self.functions]
        self.known = {f["name"]: f for f in self.functions if names.count(f["name"]) == 1 and not f.get("decorator_list")}
        self.classes = {c["name"]: next((m for m in c.get("methods", ()) if m["name"] == "__init__"), None) for c in module.get("body", ()) if c.get("node_type") == "ClassDef"}
        self.questions = []  # line, text, groups of values, what the answers must be, is it seen?

    def sees(self, body, name, owner=None):
        """Is the variable seen, here or under the name or the field that it is given to, or by who calls the function?"""
        given = [n for n in _nodes(body) if n.get("node_type") in ("Assign", "Return") and _named(n.get("value")) == name]
        rest = [x for x in given if (x["node_type"] == "Return" and owner in self.known) or _named(x.get("target")) or (x.get("target") or {}).get("node_type") == "Attribute"]
        skip = {id(x) for x in rest}
        if self.seen(self.without(body, skip), name):
            return True
        for x in rest:
            if x["node_type"] == "Return":
                if ("return", owner) not in self.open:
                    self.open.add(("return", owner))
                    if self.result(owner):
                        return True
                continue
            t = x["target"]
            key = (id(body), _named(t)) if _named(t) else ("field", t.get("attr"))
            if key not in self.open:
                self.open.add(key)
                if self.sees(body, _named(t), owner) if _named(t) else self.field(t["attr"]):
                    return True
        return False

    def without(self, v, skip):
        if isinstance(v, list):
            return [self.without(x, skip) for x in v if id(x) not in skip]
        return {k: self.without(x, skip) for k, x in v.items()} if isinstance(v, dict) else v

    def shown(self, chosen):
        return any(self.sees(_with_shown(body, chosen), "__shown", f and f["name"]) for body, f in zip(self.scopes, [*self.functions, None]))

    def result(self, name):
        return self.shown(lambda n: n.get("node_type") == "Call" and name in (_named(n.get("func")), (n.get("func") or {}).get("attr")))

    def field(self, attr):
        return self.shown(lambda n: n.get("node_type") == "Attribute" and n.get("attr") == attr)

    def asked(self):
        """What to ask: for each, the values and where they stand."""
        for body, owner in zip(self.scopes, [*self.functions, None]):
            returns = []
            for s in _statements(body):
                here = list(_nodes({k: v for k, v in s.items() if k not in ("body", "orelse", "finalbody", "handlers", "cases")}))
                if s.get("node_type") == "Return" and s.get("value"):
                    returns += [(s, v) for v in _parts(s["value"])]
                if s.get("node_type") == "Assign" and (t := s["target"]).get("node_type") == "Attribute" and self.number_field(t["attr"]):
                    yield s, f".{t['attr']}", [s["value"]], "bool", lambda a=t["attr"]: self.field(a)
                for n in here:
                    kind = n.get("node_type")
                    if kind == "UnaryOp" and n.get("op") != "not":
                        yield s, "a boolean with a sign", [n["operand"]], "bool", lambda: True
                    elif kind == "IfExp" or kind == "BoolOp" and not n.get("_chain"):
                        yield s, "a conditional expression" if kind == "IfExp" else f"… {n['op']} …", _parts(n), "both", lambda n=n: self.shown(lambda m: m is n)
                    elif kind in ("List", "Set", "Dict"):
                        items = n.get("elts") if kind != "Dict" else [e["value"] for e in n.get("entries", ()) if e.get("value")]
                        yield s, "a list or a dict", items, "both", lambda n=n, body=body: self.written(body, n)
                    elif kind == "Call":
                        yield from ((s, name, [v], "bool", see) for name, v, see in self.given(n))
            if owner and len(returns) > 1 and owner["name"] in self.known:
                name = owner["name"]
                yield [r[0] for r in returns], f"{name}(…)", [r[1] for r in returns], "both", lambda name=name: self.result(name)

    def number_field(self, attr):
        kinds = {_kind(f.get("annotation")) for c in self.module.get("body", ()) for f in c.get("fields") or () if f.get("name") == attr}
        return bool(kinds) and kinds <= set(_NUMBER)

    def given(self, call):
        """The arguments of a function of the module whose parameter is a number."""
        func = call.get("func") or {}
        name = _named(func) or func.get("attr")
        f = self.classes.get(name) if _named(func) in self.classes else self.known.get(name)
        if not f or name in self.seen.taken and f["name"] != name and name not in self.classes:
            return
        args = f.get("args") or {}
        params = [*(args.get("posonlyargs") or []), *(args.get("args") or [])]
        if params and params[0].get("arg") == "self":
            params = params[1:]
        words = {a["arg"]: a for a in [*params, *(args.get("kwonlyargs") or [])]}
        pairs = list(zip(params, call.get("args") or [])) + [(words[k], v) for k, v in (call.get("keywords") or {}).items() if k in words]
        if any(v.get("node_type") == "Starred" for _, v in pairs):
            return
        defaults = [*zip(params[::-1], (args.get("defaults") or [])[::-1]), *zip(args.get("kwonlyargs") or [], args.get("kw_defaults") or [])]
        here = {a["arg"] for a, _ in pairs}
        for a, v in [*pairs, *(d for d in defaults if d[0]["arg"] not in here and d[1])]:
            if _type(a.get("annotation")) in _NUMBER:
                yield a["arg"], v, lambda a=a: self.sees(f["body"], a["arg"], f["name"])

    def written(self, body, node):
        """Is this value, or the variable that it is given to, made a text with all that it has?"""
        names = {_named(n.get("target")) for n in _nodes(body) if n.get("node_type") == "Assign" and n.get("value") is node} - {None}
        return any(x is node or _named(x) in names for n in _nodes(body) for x in
                   ((n.get("args") or []) if n.get("node_type") == "Call" and _named(n.get("func")) in {"str", "repr", "print"} - self.seen.taken else
                    [n.get("value")] if n.get("node_type") == "FormattedValue" else []))


def _statements(body):
    for s in body:
        if s.get("node_type") not in ("FunctionDef", "ClassDef"):
            yield s
            for k in ("body", "orelse", "finalbody", "handlers", "cases"):
                yield from _statements([x for x in s.get(k) or () if isinstance(x, dict)])


def _sure(v):
    """The type that a value has for who reads it: a name, or `None`."""
    match v:
        case {"node_type": "Constant", "value": x}:
            return type(x).__name__
        case {"node_type": "Compare"} | {"node_type": "UnaryOp", "op": "not"}:
            return "bool"
        case {"node_type": "JoinedStr"}:
            return "str"
        case {"node_type": "List" | "ListComp" | "Dict" | "Tuple" | "Set" | "Lambda"}:
            return "other"
        case {"node_type": "BinOp", "op": op} if op not in _BITS:
            return "other"
    return None


def _as_function(name, body):
    return {"node_type": "FunctionDef", "name": name, "body": body, "decorator_list": [], "returns": None, "type_params": [],
            "args": {"node_type": "arguments", "args": [], "defaults": [], "kw_defaults": [], "kwarg": None, "kwonlyargs": [], "posonlyargs": [], "vararg": None}}


def two_types(module, infer):
    """The line and the name of a variable that is a boolean and a number, and is seen; or `None`. `infer` gives a module with its types: the values that
    are given to a variable of numbers are asked for, each as a variable of its own."""
    # The inference says nothing of what stands in the module: it is given this as a function too.
    apart = [n for n in module.get("body", ()) if n.get("node_type") in ("Assign", "AugAssign", "For", "If", "While", "Try", "With", "Expr")]
    twice = [_named(n.get("target")) for n in _nodes(apart) if n.get("node_type") in ("Assign", "AugAssign", "For")]
    if any(twice.count(name) > 1 for name in twice if name):
        module = infer({**module, "body": [*module["body"], _as_function("__asked_module", copy.deepcopy(apart))]})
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
        # What the functions in it give to its variables.
        inner = [f for s in _nodes(scope.get("body", ()), True) if s.get("node_type") == "FunctionDef" and (f := (s, {x for n in _nodes(s["body"]) if n.get("node_type") == "Nonlocal" for x in n["names"]}))[1]]
        theirs = [n for f, names in inner for n in _nodes(f["body"]) if n.get("node_type") in ("Assign", "AugAssign", "For") and _named(n.get("target")) in names]
        shared = {_named(n["target"]) for n in theirs}
        if shared:
            numbers |= {_named(t) for n in own + theirs if n.get("target") for t in _nodes(n["target"]) if _type(t.get("_ty")) in _NUMBER} | {
                _named(n["target"]) for n in theirs if isinstance(n.get("value"), dict) and type(n["value"].get("value")) in (int, float)} | {a for a, t in params.items() if t in _NUMBER}
        for n in own + theirs:
            kind, target = n.get("node_type"), n.get("target")
            if kind not in ("Assign", "AnnAssign", "AugAssign", "For"):
                continue
            pairs = {}
            if target.get("node_type") in ("Tuple", "List") and isinstance(n.get("value"), dict) and n["value"].get("node_type") in ("Tuple", "List"):
                pairs = {id(a): b for a, b in zip(target.get("elts", ()), n["value"].get("elts", ()))}
            for t in _nodes(target):
                name = _named(t)
                # A variable without a type may have a `float`; it matters when one of its values is a constant that is a number.
                if not name or not (_type(t.get("_ty")) in _NUMBER or name in numbers and (not t.get("_ty") or name in shared)):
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
    values = _Values(module, seen)
    more, groups = [], []
    for s, text, parts, wanted, shown in values.asked():
        sure = [_sure(v) for v in parts]
        if wanted == "bool" and sure[0] not in ("bool", None) or wanted == "both" and ("bool" not in sure and None not in sure or len(parts) < 2
                                                                                     or not {"int", "float", "other", None} & set(sure) or set(sure) == {"bool"}):
            continue
        groups.append((s, text, len(more), len(parts), wanted, shown))
        more += zip(s if isinstance(s, list) else [s] * len(parts), parts)
    if not asked and not groups:
        return None
    before = {}
    for i, (n, v) in enumerate(more):
        before.setdefault(id(n), []).append({"node_type": "Assign", "target": {"node_type": "Name", "id": f"__asked_more_{i}"}, "value": _plainly(v)})
    for i, (_, _, n, v, loop) in enumerate(asked):
        target = {"node_type": "Name", "id": f"__asked_{i}"}
        before.setdefault(id(n), []).append(
            {"node_type": "For", "target": target, "iter": v, "body": [{"node_type": "Pass"}], "orelse": []} if loop else {"node_type": "Assign", "target": target, "value": _plainly(v)})

    def with_questions(v):
        if isinstance(v, dict):
            return {k: with_questions(x) for k, x in v.items()}
        if isinstance(v, list):
            return [y for x in v for y in (*copy.deepcopy(before.get(id(x), [])), with_questions(x))]
        return v
    outside = {id(n) for n in _statements(apart)}
    if any(id(n) in outside for n, _ in more):
        module = {**module, "body": [*module["body"], _as_function("__asked_again", apart)]}
    answers = {n["id"]: _type(n.get("_ty")) for n in _nodes(infer(with_questions(module)), True) if str(_named(n)).startswith("__asked_") and n.get("_ty")}
    for i, q in enumerate(asked):
        if answers.get(f"__asked_{i}") == "bool":
            return q[:2]
    for s, text, first, count, wanted, shown in groups:
        kinds = {answers.get(f"__asked_more_{i}") for i in range(first, first + count)}
        if "bool" in kinds and (wanted == "bool" or kinds & set(_NUMBER)):
            values.open.clear()
            if shown():
                return (s[0] if isinstance(s, list) else s).get("_line"), text
    return None
