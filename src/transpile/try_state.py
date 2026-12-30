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
                 "title", "capitalize", "isdigit", "isalpha", "count", "find"}
_SCOPES = (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda, ast.ClassDef)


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


def may_raise(node):
    for n in _walk(node):
        match n:
            case ast.Call(ast.Name(name)) if name in _SAFE_CALLS:
                pass
            case ast.Call(ast.Attribute(_, name)) if name in _SAFE_METHODS:
                pass
            case ast.BinOp(op=ast.Add() | ast.Sub() | ast.Mult() | ast.BitAnd() | ast.BitOr() | ast.BitXor()):
                pass
            case ast.BinOp(op=ast.Div() | ast.FloorDiv() | ast.Mod(), right=right) if _nonzero(right):
                pass
            case ast.AugAssign(op=ast.Add() | ast.Sub() | ast.Mult() | ast.BitAnd() | ast.BitOr() | ast.BitXor()):
                pass
            case ast.AugAssign(op=ast.Div() | ast.FloorDiv() | ast.Mod(), value=right) if _nonzero(right):
                pass
            case ast.Call() | ast.BinOp() | ast.AugAssign() | ast.Subscript() | ast.Raise() | ast.Assert() | ast.Delete() | ast.With() \
                    | ast.Await() | ast.Yield() | ast.YieldFrom():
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


class _Scope:
    def __init__(self, heap, writers):
        self.heap, self.writers = heap, writers

    def changed(self, node):
        """The names that this expression or simple statement binds, or whose container it changes by value."""
        names = set()
        for n in _walk(node):
            if isinstance(n, ast.Name) and isinstance(n.ctx, (ast.Store, ast.Del)):
                names.add(n.id)
            if not self.heap:
                names |= self.contents(n)
        return names - {None, "_"}

    def contents(self, n):
        match n:
            case ast.Subscript(ctx=ast.Store() | ast.Del()) | ast.Attribute(ctx=ast.Store() | ast.Del()):
                return {_root(n)}
            case ast.Call(ast.Attribute(owner, name), args):
                found = {_root(owner)} if name in _MUTATING_METHODS else set()
                return found | ({_root(args[0])} if name in _MUTATING_LIBRARY_MEMBER_NAMES and args else set())
            case ast.Call(ast.Name(name), args):
                if name in _MUTATING_LIBRARY_MEMBER_NAMES and args:
                    return {_root(args[0])}
                return {_root(args[i]) for i in self.writers.get(name, ()) if i < len(args)}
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
                case ast.For() | ast.While() | ast.AsyncFor():
                    head = s.test if isinstance(s, ast.While) else s.iter
                    for _ in range(2):
                        before, lost = self.step(head, before, lost)
                        if not isinstance(s, ast.While):
                            before = before | self.changed(s.target)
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
                case _:
                    before, lost = self.step(s, before, lost)
        return before, lost

    def step(self, node, before, lost):
        if may_raise(node):
            lost = lost | before
            # a function may change its argument and then raise
            if not self.heap:
                for n in _walk(node):
                    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in self.writers:
                        lost = lost | self.contents(n) - {None}
        return before | self.changed(node), lost


def _reads(node):
    return {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)} \
        | {n.target.id for n in ast.walk(node) if isinstance(n, ast.AugAssign) and isinstance(n.target, ast.Name)}


def _reads_first(body):
    """(names that this block may read as they were before it, names that it surely binds)"""
    read, bound = set(), set()
    for s in body:
        read |= _reads(s) - bound
        match s:
            case ast.Assign(targets) if all(isinstance(t, ast.Name) for t in targets):
                bound |= {t.id for t in targets}
            case ast.AnnAssign(ast.Name(name), value=ast.expr()):
                bound.add(name)
    return read, bound


def _writers(tree):
    """Function of the module -> the places of the parameters whose container it changes."""
    functions = {f.name: f for f in tree.body if isinstance(f, ast.FunctionDef)}
    writers = {}
    while True:
        scope = _Scope(False, writers)
        found = {}
        for name, f in functions.items():
            changed = set().union(*(scope.contents(n) for s in f.body for n in _walk(s)))
            if places := [i for i, a in enumerate([*f.args.posonlyargs, *f.args.args]) if a.arg in changed]:
                found[name] = places
        if found == writers:
            return writers
        writers = found


def _blocks(node):
    for field in ("body", "orelse", "finalbody"):
        if block := getattr(node, field, None):
            yield block
    for h in getattr(node, "handlers", []):
        yield h.body


def lost_changes(tree, heap):
    """Of each `try` for which it can be seen: (its line, the names)."""
    writers = {} if heap else _writers(tree)
    found = []

    def scope_of(owner):
        scope = _Scope(heap, writers)
        args = getattr(owner, "args", None)
        params = {a.arg for a in [*args.posonlyargs, *args.args, *args.kwonlyargs]} if args else set()
        back = set() if heap or not args else {a.arg for i, a in enumerate([*args.posonlyargs, *args.args])
                                              if i in writers.get(owner.name, ())} & params

        def visit(body, after):
            """`after`: the names that may be read once the block is done."""
            for i, s in enumerate(body):
                if isinstance(s, _SCOPES):
                    if not isinstance(s, ast.Lambda):
                        scope_of(s) if isinstance(s, ast.FunctionDef) else visit(s.body, set())
                    continue
                read, bound = _reads_first(body[i + 1:])
                rest = read | after - bound
                if isinstance(s, (ast.For, ast.While, ast.AsyncFor)):
                    inside = _reads(s) if isinstance(s, ast.While) else set().union(*map(_reads, [*s.body, *s.orelse]))
                    visit(s.body, rest | inside)
                    visit(s.orelse, rest)
                    continue
                if isinstance(s, ast.Try):
                    check(s, rest)
                    last, _ = _reads_first(s.finalbody)
                    visit(s.body, rest | last | _reads_first(s.orelse)[0])
                    for block in (*(h.body for h in s.handlers), s.orelse):
                        visit(block, rest | last)
                    visit(s.finalbody, rest)
                    continue
                for block in _blocks(s):
                    visit(block, rest)

        def check(s, rest):
            _, lost = scope.run([*s.body, *s.orelse], set())
            seen = _reads_first(s.finalbody)[0] | back
            for h in s.handlers:
                read, bound = _reads_first(h.body)
                seen |= read - {h.name}
                if not leaves(h.body, (ast.Return, ast.Raise)):
                    seen |= rest - bound
            if names := sorted(lost & seen):
                found.append((s.lineno, names))

        # a function defined inside may read them at any time
        inner = () if isinstance(owner, ast.Module) else [n for s in owner.body for n in ast.walk(s) if isinstance(n, (ast.FunctionDef, ast.Lambda))]
        visit(owner.body, set().union(*map(_reads, inner)))

    scope_of(tree)
    return found


class _Else(ast.NodeTransformer):
    """`else` runs when the body is done, and its exceptions are not for the handlers. The backend puts it at the end of the body."""

    def __init__(self):
        self.count = 0

    def visit_Try(self, node):
        self.generic_visit(node)
        if not node.orelse or not any(may_raise(s) for s in node.orelse):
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
    _Else().visit(tree)
