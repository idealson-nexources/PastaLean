"""`try` and the locals that its body changes.

In the emitted code an exception takes the locals back to what they were where the `try` began: the handlers, the
`finally` and what follows would read these. `lost_changes` finds the names for which that can be seen. A container under
`--heap` lives in the heap, which is kept."""
import ast

from .toplevel_state import _MUTATING_LIBRARY_MEMBER_NAMES, _MUTATING_METHODS

_SAFE_CALLS = {"print", "len", "str", "repr", "range", "list", "tuple", "set", "dict", "bool", "abs", "sorted", "enumerate", "zip",
               "isinstance", "id", "reversed", "sum", "all", "any"}
_SAFE_METHODS = {"append", "extend", "add", "discard", "update", "clear", "copy", "get", "items", "keys", "values", "setdefault", "reverse",
                 "sort", "lower", "upper", "strip", "lstrip", "rstrip", "split", "replace", "startswith", "endswith", "appendleft",
                 "title", "capitalize", "isdigit", "isalpha", "count", "find", "ljust", "rjust", "zfill"}
#: What leaves its object as it is; any other method may change it.
_PURE_METHODS = {"copy", "get", "items", "keys", "values", "lower", "upper", "strip", "lstrip", "rstrip", "split", "rsplit", "replace",
                 "startswith", "endswith", "title", "capitalize", "swapcase", "isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower",
                 "count", "find", "rfind", "index", "rindex", "join", "format", "zfill", "ljust", "rjust", "center", "partition", "rpartition",
                 "splitlines", "encode", "decode", "union", "intersection", "difference", "issubset", "issuperset", "isdisjoint",
                 "most_common", "elements", "bit_length", "is_integer"}
_SCOPES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)
_JUMPS = (ast.Break, ast.Continue)
_PLAIN = (ast.Add, ast.Sub, ast.Mult, ast.BitAnd, ast.BitOr, ast.BitXor)


def _walk(node):
    """The nodes that run with this one: not the body of a function that is defined in it."""
    todo = [node]
    while todo:
        node = todo.pop()
        yield node
        if not isinstance(node, _SCOPES):
            todo.extend(ast.iter_child_nodes(node))


def _nonzero(node):
    return isinstance(node, ast.Constant) and bool(node.value) and not isinstance(node.value, str)


class Own:
    """What the program defines: `own.names`, those that it defines; `own.operators`, whether an
    operator, `print` or a loop may run one."""

    def __init__(self, tree):
        nodes = list(ast.walk(tree))
        self.names = {n.name for n in nodes if isinstance(n, _SCOPES) and not isinstance(n, ast.Lambda)}
        self.aliases, self.modules = {}, set()
        for n in nodes:
            if isinstance(n, ast.ImportFrom):
                self.aliases |= {a.asname or a.name: a.name for a in n.names}
            elif isinstance(n, ast.Import):
                self.modules |= {(a.asname or a.name).split(".")[0] for a in n.names}
        self.bound = {n.id for n in nodes if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)} \
            | {n.arg for n in nodes if isinstance(n, ast.arg)} | self.names | set(self.aliases)
        self.operators = False
        self.operators = any(self.may_raise(s) for n in nodes if isinstance(n, ast.FunctionDef) and n.name.startswith("__")
                             and n.name not in ("__init__", "__post_init__") for s in n.body)

    def safe_call(self, n):
        match n:
            case ast.Call(ast.Name("min" | "max" as name), [_, _, *_], []) if name not in self.bound:
                return True
            case ast.Call(ast.Name(name), args, words) if name in _SAFE_CALLS and name not in self.bound:
                if name == "range" and len(args) == 3 and not (_nonzero(args[2]) or isinstance(args[2], ast.UnaryOp) and _nonzero(args[2].operand)):
                    return False
                return all(w.arg in ("sep", "end", "reverse", "start") for w in words) and (name != "str" or len(args) < 2)
            case ast.Call(ast.Attribute(_, name), args, words) if name in _SAFE_METHODS and name not in self.names:
                return not words and (name != "split" or not args or bool(getattr(args[0], "value", None)))
        return False

    def may_raise(self, node):
        """False only for what is known to go through."""
        for n in _walk(node):
            match n:
                case ast.BinOp(left, op, right) if isinstance(op, _PLAIN) or isinstance(op, (ast.Div, ast.FloorDiv, ast.Mod)) and _nonzero(right) \
                        and not isinstance(left, (ast.Constant, ast.JoinedStr)):
                    ok = not self.operators
                case ast.AugAssign(op=op, value=right) if isinstance(op, _PLAIN) or isinstance(op, (ast.Div, ast.FloorDiv, ast.Mod)) and _nonzero(right):
                    ok = not self.operators
                case ast.Call():
                    ok = self.safe_call(n) and not self.operators
                case ast.Attribute(_, name):
                    ok = name not in self.names
                case ast.Tuple(ctx=ast.Store()) | ast.List(ctx=ast.Store()):
                    ok = False
                case ast.FormattedValue(format_spec=spec):
                    ok = spec is None and not self.operators
                case ast.Compare() | ast.UnaryOp() | ast.BoolOp() | ast.IfExp() | ast.comprehension():
                    ok = not self.operators
                case ast.Slice():
                    ok = True
                case ast.Subscript(slice=ast.Slice(step=None)):
                    ok = True
                case ast.expr() | ast.expr_context() | ast.operator() | ast.unaryop() | ast.boolop() | ast.cmpop() | ast.keyword() | ast.arguments() \
                        | ast.arg() | ast.Expr() | ast.Assign() | ast.AnnAssign() | ast.Pass() | ast.Return() | ast.Break() | ast.Continue() \
                        | ast.If() | ast.For() | ast.While() | ast.Try() | ast.ExceptHandler() | ast.Global() | ast.Nonlocal() | ast.FunctionDef():
                    ok = not isinstance(n, (ast.Subscript, ast.BinOp, ast.Await, ast.Yield, ast.YieldFrom)) \
                        and not (isinstance(n, (ast.If, ast.For, ast.While)) and self.operators)
                case _:
                    ok = False
            if not ok:
                return True
        return False


def leaves(body, by=(ast.Return, ast.Raise, ast.Break, ast.Continue)):
    """Does the end of this block never go on to what follows it?"""
    if not body:
        return False
    match body[-1]:
        case ast.If(_, then, other):
            return leaves(then, by) and leaves(other, by)
        case ast.Try(b, handlers, other, final):
            return leaves(final, by) or (leaves(b, by) or leaves(other, by)) and all(leaves(h.body, by) for h in handlers)
    return isinstance(body[-1], by)


def _root(node):
    while isinstance(node, (ast.Subscript, ast.Attribute, ast.Starred)):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def _names(nodes):
    return {n.id for a in nodes for n in ast.walk(a) if isinstance(n, ast.Name)}


def _outer(node):
    """The call that a simple statement ends with, when it is one."""
    value = getattr(node, "value", None) if isinstance(node, (ast.Expr, ast.Assign, ast.AnnAssign, ast.AugAssign, ast.Return)) else None
    return value if isinstance(value, ast.Call) else None


class _Scope:
    """`writers`: function or method of the program -> the places of the parameters whose container it changes. `closed`: the
    names that the functions made inside this one change."""

    def __init__(self, heap, own, writers, closed=frozenset()):
        self.heap, self.own, self.writers, self.closed = heap, own, writers, closed

    def changed(self, node):
        """The names that this expression or simple statement binds, or whose container it changes by value."""
        names = set()
        for n in _walk(node):
            match n:
                case ast.Name(name, ast.Store() | ast.Del()) | ast.MatchAs(name=name) | ast.MatchStar(name) | ast.MatchMapping(rest=name):
                    names.add(name)
                case ast.Import(aliases) | ast.ImportFrom(names=aliases):
                    names |= {a.asname or a.name.split(".")[0] for a in aliases}
            names |= self.effects(n)
        return names - {None, "_"}

    def effects(self, n):
        """What a node changes besides the names that it binds."""
        found = set() if self.heap else self.contents(n)
        match n:
            case ast.Call(ast.Attribute(owner, _), [ast.GeneratorExp() as items]) if self.own.may_raise(items):
                # Python keeps what was added before the exception; with a heap too, the emitted code adds all or nothing.
                found = found | {_root(owner)}
        if self.closed and isinstance(n, ast.Call) and not self.own.safe_call(n):
            found |= self.closed
        return found - {None, "_"}

    def written(self, name, args, words):
        places = self.writers.get(name, ())
        if places and (words or any(isinstance(a, ast.Starred) for a in args)):
            return _names([*args, *(w.value for w in words)])
        return {_root(args[i]) for i in places if i < len(args)}

    def contents(self, n):
        match n:
            case ast.Subscript(ctx=ast.Store() | ast.Del()) | ast.Attribute(ctx=ast.Store() | ast.Del()):
                return {_root(n)}
            case ast.Call(ast.Attribute(owner, name), args, words):
                found = {_root(args[0])} if name in _MUTATING_LIBRARY_MEMBER_NAMES and args else set()
                found |= self.written(name, [owner, *args], words)
                if name in _MUTATING_METHODS or name not in _PURE_METHODS and name not in self.own.names:
                    found.add(_root(owner))
                return found - self.own.modules
            case ast.Call(ast.Name(name), args, words):
                if self.own.aliases.get(name, name) in _MUTATING_LIBRARY_MEMBER_NAMES and args:
                    return {_root(args[0])}
                return self.written(name, args, words)
        return set()

    def run(self, body, before):
        """(names changed after the block, names of which a change may be lost), from those changed before it."""
        lost = set()
        for s in body:
            match s:
                case ast.If(test, then, other):
                    before, lost = self.step(test, before, lost)
                    a, la = self.run(then, before)
                    b, lb = self.run(other, before)
                    before, lost = a | b, lost | la | lb
                case ast.Match(subject, cases):
                    before, lost = self.step(subject, before, lost)
                    ends = [before]
                    for c in cases:
                        inside = before | self.changed(c.pattern)
                        lost = lost | inside
                        if c.guard:
                            inside, lost = self.step(c.guard, inside, lost)
                        inside, more = self.run(c.body, inside)
                        ends.append(inside)
                        lost = lost | more
                    before = set().union(*ends)
                case ast.For() | ast.While() | ast.AsyncFor():
                    head = s.test if isinstance(s, ast.While) else s.iter
                    for _ in range(2):
                        before, lost = self.step(head, before, lost)
                        if not isinstance(s, ast.While):
                            before, lost = self.step(s.target, before, lost)
                        inside, more = self.run(s.body, before)
                        before, lost = before | inside, lost | more
                    before, more = self.run(s.orelse, before)
                    lost |= more
                case ast.Try():
                    start = before
                    for block in (s.body, *(h.body for h in s.handlers), s.orelse, s.finalbody):
                        inside, more = self.run(block, start)
                        start, lost = start | inside, lost | more
                    before = start
                case ast.With() | ast.AsyncWith():
                    before = before.union(*(self.changed(i) for i in s.items))
                    lost |= before
                    before, more = self.run(s.body, before)
                    lost |= more
                case ast.FunctionDef() | ast.ClassDef():
                    before = before | {s.name}
                case ast.stmt() if hasattr(s, "body"):
                    before = before | self.changed(s)
                    lost |= before
                case _:
                    before, lost = self.step(s, before, lost)
        return before, lost

    def step(self, node, before, lost):
        changed = self.changed(node)
        if self.own.may_raise(node):
            lost = lost | before | self.early(node, changed)
        return before | changed, lost

    def early(self, node, changed):
        """What the statement may have changed when it raises: all but the one thing that it does last."""
        match node:
            case ast.Assign([_], _) | ast.AnnAssign() | ast.AugAssign() | ast.Expr() | ast.Return():
                target = node.targets[0] if isinstance(node, ast.Assign) else getattr(node, "target", None)
            case ast.expr():
                target = None
            case _:
                return changed
        flat = isinstance(target, ast.Name) or isinstance(target, (ast.Tuple, ast.List)) and all(isinstance(t, ast.Name) for t in target.elts)
        last = {id(n) for n in ast.walk(target)} if target and flat else {id(target)}
        call = _outer(node)
        if call and isinstance(call.func, ast.Attribute) and call.func.attr in _MUTATING_METHODS and call.func.attr not in self.own.names \
                and (target is None or flat) and not any(isinstance(a, ast.GeneratorExp) for a in call.args):
            # `xs.append(e)`, `x = xs.pop()`: it fails or it is done
            found = self.effects(call) & self.closed
            last.add(id(call))
        else:
            found = set()
        if isinstance(target, (ast.Tuple, ast.List)) and not flat:
            return changed
        for n in _walk(node):
            if id(n) not in last:
                if isinstance(n, ast.Name) and isinstance(n.ctx, (ast.Store, ast.Del)):
                    found.add(n.id)
                found |= self.effects(n)
        return found - {None, "_"}


def _reads(node):
    return {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)} \
        | {n.target.id for n in ast.walk(node) if isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name)}


def _jumps(body):
    return any(isinstance(n, _JUMPS) for s in body for n in _walk(s))


def _first_reads(s):
    """What a statement may read as it was before it."""
    match s:
        case ast.Try(body, handlers, other, final):
            read, bound = _reads_first(body)
            return read.union(*(_reads_first(h.body)[0] - {h.name} for h in handlers), _reads_first(other)[0] - bound, _reads_first(final)[0])
        case ast.If(test, body, other):
            return _reads(test) | _reads_first(body)[0] | _reads_first(other)[0]
        case ast.For(target, head, body, other):
            return _reads(head) | _reads(target) | _reads_first(body)[0] - _names([target]) | _reads_first(other)[0]
        case ast.While(test, body, other):
            return _reads(test) | _reads_first(body)[0] | _reads_first(other)[0]
    return _reads(s)


def _reads_first(body):
    """(names that this block may read as they were before it, names that it surely binds before anything leaves it)"""
    read, bound, sure = set(), set(), True
    for s in body:
        read |= _first_reads(s) - bound
        sure = sure and not _jumps([s])
        match s:
            case ast.Assign(targets) if sure and all(isinstance(t, ast.Name) for t in targets):
                bound |= {t.id for t in targets}
            case ast.AnnAssign(ast.Name(name), value=ast.expr()) if sure:
                bound.add(name)
    return read, bound


def _params(f):
    return [a.arg for a in [*f.args.posonlyargs, *f.args.args]]


def _writers(tree, own):
    """Function or method of the program -> the places of the parameters whose container it changes. Two of one name are one."""
    functions = [f for f in ast.walk(tree) if isinstance(f, ast.FunctionDef)]
    writers = {}
    while True:
        scope = _Scope(False, own, writers)
        found = {}
        for f in functions:
            changed = set().union(*(scope.contents(n) for s in f.body for n in ast.walk(s)))
            if places := {i for i, a in enumerate(_params(f)) if a in changed}:
                found[f.name] = found.get(f.name, set()) | places
        # A class is called as its `__init__`, without the object.
        for c in ast.walk(tree):
            if isinstance(c, ast.ClassDef) and any(isinstance(f, ast.FunctionDef) and f.name == "__init__" for f in c.body):
                if places := {i - 1 for i in found.get("__init__", ()) if i}:
                    found[c.name] = places
        if found == writers:
            return writers
        writers = found


def _blocks(node):
    for field in ("body", "orelse", "finalbody"):
        if block := getattr(node, field, None):
            yield block
    for part in (*getattr(node, "handlers", []), *getattr(node, "cases", [])):
        yield part.body


def _declared(f):
    return {name for n in _walk(ast.Module(f.body, [])) if isinstance(n, (ast.Global, ast.Nonlocal)) for name in n.names}


def lost_changes(tree, heap):
    """Of each `try` for which it can be seen: (its line, the names)."""
    own = Own(tree)
    writers = {} if heap else _writers(tree, own)
    found = []

    def scope_of(owner, nested=False):
        module = isinstance(owner, ast.Module)
        # A function made inside may read them at any time, and change them when it is called.
        inner = [] if module else [n for s in owner.body for n in ast.walk(s) if isinstance(n, (ast.FunctionDef, ast.Lambda))]
        plain = _Scope(heap, own, writers)
        closed = set()
        for f in inner:
            if isinstance(f, ast.FunctionDef):
                closed |= _declared(f)
                closed |= set().union(*(plain.effects(n) for s in f.body for n in ast.walk(s))) - set(_params(f))
            else:
                closed |= plain.changed(f.body)
        declared = set() if module else _declared(owner)
        for f in tree.body:
            if isinstance(f, ast.FunctionDef):
                closed |= _declared(f)
        scope = _Scope(heap, own, writers, frozenset(closed - {None, "_"}))
        params = set() if module else set(_params(owner))
        local = params | ({n.id for s in owner.body for n in _walk(s) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)} - declared)
        back = set() if heap or module else {a for i, a in enumerate(_params(owner)) if i in writers.get(owner.name, ())}

        hidden = set().union(*map(_reads, inner))
        stores = [n for s in owner.body for n in _walk(s) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)]

        def first(body):
            """What a block may read as it was before it, also by a function made inside that it may call."""
            read, bound = _reads_first(body)
            called = any(isinstance(n, ast.Call) and not own.safe_call(n) for s in body for n in _walk(s))
            return read | (hidden if called else set()), bound

        def visit(body, after, jump=frozenset()):
            """`after`: the names that may be read once the block is done; `jump`: those after a `break` or a `continue`."""
            for i, s in enumerate(body):
                if isinstance(s, _SCOPES):
                    if isinstance(s, ast.FunctionDef):
                        scope_of(s, not module)
                    elif isinstance(s, ast.ClassDef):
                        visit(s.body, set())
                    continue
                read, bound = _reads_first(body[i + 1:])
                rest = read | after - bound
                if isinstance(s, (ast.For, ast.While, ast.AsyncFor)):
                    # The next turn, then `else`.
                    inside = _reads_first(s.body)[0] | set().union(*map(_reads, s.orelse))
                    inside = inside | _reads(s.test) if isinstance(s, ast.While) else inside - _names([s.target]) | _reads_first(s.orelse)[0]
                    visit(s.body, rest | inside, rest | inside)
                    visit(s.orelse, rest, jump)
                    continue
                if isinstance(s, ast.Try):
                    check(s, rest, jump)
                    last, _ = _reads_first(s.finalbody)
                    visit(s.body, rest | last | _reads_first(s.orelse)[0], jump | last)
                    for block in (*(h.body for h in s.handlers), s.orelse):
                        visit(block, rest | last, jump | last)
                    visit(s.finalbody, rest, jump)
                    continue
                for block in _blocks(s):
                    visit(block, rest, jump)

        def check(s, rest, jump):
            _, lost = scope.run([*s.body, *s.orelse], set())
            seen = set(back)
            if not module:
                seen |= lost & declared
                if nested:
                    seen |= lost - local
            for h in s.handlers:
                read, bound = first(h.body)
                seen |= read - {h.name}
                if _jumps(h.body):
                    seen |= jump
                if not leaves(h.body, (ast.Return, ast.Raise)):
                    seen |= rest - bound
                    # Bound nowhere else: Python has no such name after the handler.
                    inside = {id(n) for b in s.body for n in ast.walk(b)}
                    elsewhere = params | declared | {n.id for n in stores if id(n) not in inside}
                    if not module and any(own.may_raise(b) for b in s.body):
                        lost |= {n.id for n in stores if id(n) in inside} - elsewhere - {"_"}
            # `finally` reads the locals of before the `try`, however it was left.
            every, _ = scope.run([s_ for block in (s.body, *(h.body for h in s.handlers), s.orelse) for s_ in block], set())
            if names := sorted(lost & seen | every & first(s.finalbody)[0]):
                found.append((s.lineno, names))

        visit(owner.body, hidden)

    scope_of(tree)
    return found


class _Else(ast.NodeTransformer):
    """`else` runs when the body is done, and its exceptions are not for the handlers. The backend puts it at the end of the body."""

    def __init__(self, own):
        self.count, self.own = 0, own

    def visit_Try(self, node):
        self.generic_visit(node)
        if not node.orelse or not any(self.own.may_raise(s) for s in node.orelse):
            return node
        other, node.orelse = node.orelse, []
        if leaves(node.body):
            return node
        out = []
        if not all(leaves(h.body) for h in node.handlers):
            self.count += 1
            done = f"p'_done_{self.count}"
            out.append(ast.Assign([ast.Name(done, ast.Store())], ast.Constant(False)))
            node.body.append(ast.Assign([ast.Name(done, ast.Store())], ast.Constant(True)))
            other = [ast.If(ast.Name(done, ast.Load()), other, [])]
        final, node.finalbody = node.finalbody, []
        out += [node, *other]
        if final:
            out = [ast.Try(out, [], [], final)]
        return [ast.fix_missing_locations(ast.copy_location(s, node)) for s in out]


def move_else(tree):
    _Else(Own(tree)).visit(tree)
