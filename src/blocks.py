"""Functions of one file with branches, loops, item writes and `pop`: the certificate of the rule `blocks`.

As `calls.py`, whose files it takes too, for the functions that this one does not read; the backend reads them again
(`PastaLean/PyVerify/Strict/BlocksTask.lean`). The text of a body is that of its statements in order.
"""
import ast

from . import calls
from .strict import FIXED, RELATIONS, SIGNS, TYPES, Outside

RESULTS = {**calls.RESULTS, "bool": "bool"}
#: The facts of the entry besides the types of its parameters, in the order of `BlocksTask.lean`.
ORDER = ("builtin-len", "builtin-range", "builtin-ValueError", "append-succeeds", "allocation-unobserved", "functions-kept",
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

    results, types = RESULTS, TYPES | {"bool": "bool"}

    def steps(self, body):
        self.bound = set(self.names)
        self.turns = 0
        if self.result == "?":
            # Without annotation, the first `return` says what the result is.
            if not any(isinstance(n, ast.Return) and n.value is not None for n in ast.walk(self.fn)):
                self.result = None
        said = self.block(body)
        self.loops = any(isinstance(n, ast.For) and not self.ranged(n.iter) and not self.quiet(n.body) for n in ast.walk(self.fn))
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

    def quiet(self, body):
        """The block changes no list that was there before it: `Block.quiet`."""
        for n in (n for s in body for n in ast.walk(s)):
            match n:
                case ast.Call(ast.Attribute()) | ast.Assign([ast.Subscript()]) | ast.AugAssign(ast.Subscript()):
                    return False
                case ast.Call(ast.Name(f)) if f in self.before and any(k not in ("int", "bool") for k in self.before[f].params):
                    return False
        return True

    def kind(self, node):
        match node:
            case ast.Name(x) if x in self.kinds and x not in self.bound:
                raise Outside(f"unbound name {x}")
            case ast.Name(x) if self.kinds.get(x) == "bool":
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

    def step(self, node, last):
        match node:
            case ast.Pass():
                return ""
            case ast.Return() | ast.Raise() | ast.Break() | ast.Continue() if not last:
                raise Outside(f"a statement after {type(node).__name__}")
            case ast.Return() if self.turns:
                raise Outside("a return in a loop")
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
            case ast.For(x, src, inner, other, None):
                if self.ranged(src):
                    if len(src.args) != 1 or src.keywords:
                        raise Outside("range with a start")
                    self.seen.add("builtin-range")
                    src = f"range({self.integer(src.args[0])})"
                else:
                    src = self.list(src)
                old = set(self.bound)
                x = self.bind(x, "int")
                self.turns += 1
                said = self.block(inner)
                src = f"kept({src})" if not src.startswith("range(") and self.quiet(inner) else src
                said = f"for {x} in {src}: [{said}]"
                self.turns -= 1
                self.bound = set(old)
                if other:
                    said += f" else: [{self.inside(other)[0]}]"
                return said + "; "
        raise Outside(type(node).__name__)


def propose(tree, entry=None):
    return calls.propose(tree, entry, "blocks", Reading, ORDER)
