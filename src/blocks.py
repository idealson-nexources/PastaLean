"""Functions of one file with branches, loops, item writes and `pop`: the certificate of the rule `blocks`.

As `calls.py`, whose files it takes too, for the functions that this one does not read; the backend reads them again
(`PastaLean/PyVerify/Strict/BlocksTask.lean`). The text of a body is that of its statements in order.
"""
import ast

from . import calls
from .strict import FIXED, RELATIONS, SIGNS, TYPES, Outside

RESULTS = {**calls.RESULTS, "bool": "bool"}
#: The facts of the entry besides the types of its parameters, in the order of `BlocksTask.lean`.
ORDER = ("builtin-len", "builtin-range", "builtin-enumerate", "builtin-ValueError", "append-succeeds", "allocation-unobserved", "functions-kept",
         "calls-succeed")
WORDS = {ast.FloorDiv: "//", ast.Mod: "%", ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^"}
#: By a constant only: `<<` is a product and `>>` a division, by a power of 2.
POWERS = {ast.LShift: "*", ast.RShift: "//", ast.Pow: "**"}
ENDS = (ast.Return, ast.Raise, ast.Break, ast.Continue)


def simple(node):
    """Evaluated twice, it is as evaluated once."""
    return isinstance(node, (ast.Name, ast.Constant))


class Reading(calls.Reading):
    """One function, numbered as `Blocks.Fn`. `bound` has the names that every path to this point has bound."""

    results, types = RESULTS, TYPES | {"bool": "bool", "list[bool]": "flags"}

    def steps(self, body):
        self.bound = set(self.names)
        if self.result == "?":
            # Without annotation, the first `return` says what the result is.
            if not any(isinstance(n, ast.Return) and n.value is not None for n in ast.walk(self.fn)):
                self.result = None
        said = self.block(body)
        self.loops = any(isinstance(n, ast.For) and not self.ranged(n.iter) and not self.kept(n) for n in ast.walk(self.fn))
        if self.result is not None and self.falls(body):
            raise Outside("end-without-return")
        return said

    def falls(self, body):
        """May the block end without a jump?"""
        if not body or isinstance(body[-1], ENDS):
            return not body
        last = body[-1]
        return not isinstance(last, ast.If) or self.falls(last.body) or self.falls(last.orelse)

    @staticmethod
    def ranged(node):
        return isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "range"

    @staticmethod
    def numbered(node):
        """The list and the first number of `enumerate(…)`."""
        match node:
            case ast.Call(ast.Name("enumerate"), [xs], []):
                return xs, ast.Constant(0)
            case ast.Call(ast.Name("enumerate"), [xs, a], []) | ast.Call(ast.Name("enumerate"), [xs], [ast.keyword("start", a)]):
                return xs, a
            case ast.Call(ast.Name("enumerate")):
                raise Outside("arguments of enumerate")

    def kept(self, loop):
        """May the list be read once, before the first turn?"""
        pair = self.numbered(loop.iter)
        return self.quiet(loop.body + ([pair[1]] if pair else []))

    def quiet(self, body):
        """The block changes no list that was there before it: `Block.quiet`."""
        for n in (n for s in body for n in ast.walk(s)):
            match n:
                case ast.Call(ast.Attribute()) | ast.Assign([ast.Subscript()]) | ast.AugAssign(ast.Subscript()):
                    return False
                case ast.Call(ast.Name(f)) if f in self.before and any(k not in ("int", "bool") for k in self.before[f].params):
                    return False
        return True

    def flags(self, node):
        """The text of a list of truth values, which only a name gives, or `None`."""
        return self.slot(node, "flags") if isinstance(node, ast.Name) and self.kind(node) == "flags" else None

    def kind(self, node):
        match node:
            case ast.Name(x) if x in self.kinds and x not in self.bound:
                raise Outside(f"unbound name {x}")
            case ast.Name(x) if self.kinds.get(x) == "bool":
                return "bool"
            case ast.Subscript(xs, _) | ast.Call(ast.Attribute(xs, "pop")) if self.flags(xs):
                return "bool"
            case ast.Compare() | ast.BoolOp() | ast.UnaryOp(ast.Not()) | ast.Constant(value=bool()):
                return "bool"
        return super().kind(node)

    def operation(self, x, op, y):
        """`x` has been read."""
        if type(op) not in POWERS:
            return f"({x} {(SIGNS | WORDS)[type(op)]} {self.integer(y)})"
        if not isinstance(y, ast.Constant) or type(y.value) is not int or y.value > 1024:
            raise Outside(f"{type(op).__name__} by what is no constant up to 1024")
        return f"({x} {POWERS[type(op)]} {y.value if isinstance(op, ast.Pow) else 2 ** y.value})"

    def integer(self, node):
        match node:
            case ast.Call(ast.Name("len"), [x], []) if xs := self.flags(x):
                self.seen.add("builtin-len")
                return f"len({xs})"
            case ast.UnaryOp(ast.Invert(), x):
                return f"((-{self.integer(x)}) - 1)"
            case ast.BinOp(x, op, y) if type(op) in WORDS or type(op) in POWERS:
                return self.operation(self.integer(x), op, y)
            case ast.Call(ast.Attribute(xs, "pop"), [] | [_] as at, []) if not isinstance(xs, ast.List):
                xs = self.list(xs)
                self.writes.append(xs)
                return f"{xs}.pop({self.integer(at[0]) if at else '(-1)'})"
        return super().integer(node)

    def truth(self, node):
        match node:
            case ast.Constant(value=bool() as b):
                return str(b)
            case ast.Name():
                return self.slot(node, "bool")
            case ast.Compare(a, ops, bs) if all(type(op) in RELATIONS for op in ops):
                if not all(simple(b) for b in bs[:-1]):
                    return f"({self.integer(a)}" + "".join(
                        f" {RELATIONS[type(op)]} {self.integer(b)}" for op, b in zip(ops, bs)) + ")"
                pairs = [f"({self.integer(x)} {RELATIONS[type(op)]} {self.integer(y)})" for x, op, y in zip([a, *bs], ops, bs)]
                return self.fold("and", pairs)
            case ast.UnaryOp(ast.Not(), a):
                return f"(not {self.truth(a)})"
            case ast.BoolOp(op, parts):
                return self.fold("and" if isinstance(op, ast.And) else "or", [self.truth(p) for p in parts])
            case ast.Subscript(at, k) if (xs := self.flags(at)) and not isinstance(k, ast.Slice):
                return f"{xs}[{self.integer(k)}]"
            case ast.Call(ast.Attribute(at, "pop"), [] | [_] as k, []) if xs := self.flags(at):
                self.writes.append(xs)
                return f"{xs}.pop({self.integer(k[0]) if k else '(-1)'})"
            case ast.Call(ast.Name(f), _, []) if f in self.before and self.before[f].result == "bool":
                return self.call(node)
        raise Outside(f"condition: {type(node).__name__}")

    @staticmethod
    def fold(word, parts):
        said = parts[-1]
        for p in reversed(parts[:-1]):
            said = f"({p} {word} {said})"
        return said

    def bind(self, node, kind):
        said = super().bind(node, kind)
        self.bound.add(node.id)
        return said

    def inside(self, body):
        """The text of a block, and the names bound after it; those bound before it are bound again."""
        old = set(self.bound)
        said, new = self.block(body), self.bound
        self.bound = old
        return said, new

    def place(self, node):
        if not isinstance(node.value, (ast.Name, ast.Subscript, ast.Call)) or isinstance(node.slice, ast.Slice):
            raise Outside("target")

    def block(self, body):
        return "".join(self.step(node, i == len(body) - 1) for i, node in enumerate(body))

    def loop(self, head, names, inner, other, kind="int"):
        old = set(self.bound)
        said = ", ".join(self.bind(x, kind) for x in names)
        if kind == "bool" and any(x.id in old for x in names):
            raise Outside("a loop variable that has a truth value before")
        names = said
        said = f"{head.replace('{}', names, 1)}: [{self.block(inner)}]"
        self.bound = set(old)
        return said + (f" else: [{self.inside(other)[0]}]" if other else "") + "; "

    def step(self, node, last):
        match node:
            case ast.Pass():
                return ""
            case ast.Return() | ast.Raise() | ast.Break() | ast.Continue() if not last:
                raise Outside(f"a statement after {type(node).__name__}")
            case ast.Return(None) if self.result is None:
                return "return; "
            case ast.Return(x) if x is not None and self.result is not None:
                if self.result == "?" and self.kind(x) in ("int", "ints", "bool"):
                    self.result = self.kind(x)
                if self.kind(x) != self.result:
                    raise Outside("Return")
                return f"return {dict(int=self.integer, ints=self.list, bool=self.truth)[self.result](x)}; "
            case ast.Raise(ast.Call(ast.Name("ValueError"), [ast.Constant(value=str() as text)], []), None):
                try:
                    text.encode()
                except UnicodeEncodeError:
                    raise Outside("message") from None
                self.seen.add("builtin-ValueError")
                return f"raise ValueError {text}; "
            case ast.Break():
                return "break; "
            case ast.Continue():
                return "continue; "
            case ast.Assign([ast.Subscript(at, k) as x], e) if xs := self.flags(at):
                self.place(x)
                if self.kind(e) != "bool":
                    raise Outside("an item that is no truth value")
                e, k = self.truth(e), self.integer(k)
                self.writes.append(xs)
                return f"{xs}[{k}] = {e}; "
            case ast.Assign([ast.Subscript(at, k) as x], e):
                self.place(x)
                if self.kind(e) != "int":
                    raise Outside("an item that is no integer")
                e = self.integer(e)
                at = self.list(at)
                k = self.integer(k)
                self.writes.append(at)
                return f"{at}[{k}] = {e}; "
            case ast.Assign([x], e) | ast.AnnAssign(x, _, e, 1) if e is not None:
                kind = self.kind(e)
                if kind not in ("int", "ints", "bool") or isinstance(node, ast.AnnAssign) and \
                        self.types.get(ast.unparse(node.annotation)) != kind:
                    raise Outside("type of a local")
                e = dict(int=self.integer, ints=self.list, bool=self.truth)[kind](e)
                return f"{self.bind(x, kind)} = {e}; "
            case ast.AugAssign(ast.Subscript(at, k) as x, op, e) if type(op) in SIGNS:
                self.place(x)
                at = self.list(at)
                k = self.integer(k)
                e = self.integer(e)
                self.writes.append(at)
                return f"{at}[{k}] {SIGNS[type(op)]}= {e}; "
            case ast.AugAssign(ast.Name() as x, op, e) if type(op) in SIGNS | WORDS | POWERS:
                x = self.slot(x, "int")
                return f"{x} = {self.operation(x, op, e)}; "
            case ast.Expr(ast.Call(ast.Attribute(at, "append" | "remove" | "pop" as method), e)) if xs := self.flags(at):
                if method != "append" or len(e) != 1 or node.value.keywords:
                    raise Outside(f"{method} on a list of truth values")
                self.seen.add("append-succeeds")
                self.writes.append(xs)
                return f"{xs}.append({self.truth(e[0])}); "
            case ast.Expr(ast.Call(ast.Attribute(_, "pop")) as call):
                return f"{self.integer(call)}; "
            case ast.Expr(ast.Call(ast.Attribute(xs, "append" | "remove" as method), [e], [])) if not isinstance(xs, ast.List):
                if method == "append":
                    self.seen.add("append-succeeds")
                xs = self.list(xs)
                self.writes.append(xs)
                return f"{xs}.{method}({self.integer(e)}); "
            case ast.Expr(ast.Call(ast.Name(f)) as call) if f in self.before:
                return f"{self.call(call)}; "
            case ast.If(test, yes, no):
                test = self.truth(test)
                (one, a), (two, b) = self.inside(yes), self.inside(no)
                self.bound = b if isinstance(yes[-1], ENDS) else a if no and isinstance(no[-1], ENDS) else a & b
                return f"if {test}: [{one}] else: [{two}]; "
            case ast.While(test, inner, other):
                return self.loop(f"while {self.truth(test)}", [], inner, other)
            case ast.For(x, src, inner, other, None):
                flags = None
                if self.ranged(src):
                    if not 1 <= len(src.args) <= 3 or src.keywords:
                        raise Outside("arguments of range")
                    self.seen.add("builtin-range")
                    parts = [self.integer(a) for a in src.args]
                    src = f"range({', '.join(parts + ['1'] * (len(parts) == 2))})"
                elif pair := self.numbered(src):
                    if not isinstance(x, ast.Tuple) or [type(e) for e in x.elts] != [ast.Name] * 2 or x.elts[0].id == x.elts[1].id:
                        raise Outside("target of enumerate")
                    self.seen.add("builtin-enumerate")
                    xs, a = self.list(pair[0]), self.integer(pair[1])
                    src = f"enumerate({f'kept({xs})' if self.kept(node) else xs}, {a})"
                else:
                    flags = self.flags(src)
                    src = flags or self.list(src)
                    src = f"kept({src})" if self.kept(node) else src
                xs = x.elts if src.startswith("enumerate(") else [x]
                return self.loop(f"for {{}} in {src}", xs, inner, other, "bool" if flags else "int")
        raise Outside(type(node).__name__)


def propose(tree, entry=None):
    return calls.propose(tree, entry, "blocks", Reading, ORDER)
