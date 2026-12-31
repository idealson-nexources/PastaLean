"""Every obstacle between a module and the strict rules, not only the first one.

`diagnose(source)` reads each function whatever its annotations are and goes on after an obstacle. It is a report:
it admits nothing, and no translation depends on it. It needs no backend; with a `Session` it also gives the
selector's answer and what the backend refused.

The report agrees with the selector (`tests/test_diagnose.py`): for each rule of `strict.py`, the obstacles of the
stage `selector` that name the rule are none exactly when the rule takes the function. Those of the stage
`backend` are the refusals of the certificate that can be told from the text (`docs/diagnose.md`).
"""
import ast
import builtins
import copy
import itertools
import json
import sys

from . import blocks, calls, split, strict
from .annotate import with_texts_read
from .imports import Kept, without_imports
from .strict import FIXED, RELATIONS, SIGNS, Outside, digest, span

SCHEMA = 1
PHASES = ("file structure", "annotation", "statement", "expression", "missing fact", "effect", "certificate", "law")

ANY = "?"
KINDS = {"int": "int", "list[int]": "ints", "list[list[int]]": "rows", "str": "text", "dict[str, list[int]]": "shelf"}
RESULTS = {"int": "int", "None": "none", "bool": "bool", "tuple[int, bool]": "pair"}
SAID = {"int": "an integer", "ints": "a list of integers", "rows": "a list of lists", "text": "a text",
        "shelf": "a dict of lists", "none": "None", "bool": "a truth value", "pair": "a pair"}

#: What each rule takes for the parameters and for the result, and the function of `strict.py` that decides.
TAKES = {
    "straight": ({"int", "ints", "rows"}, {"int", "none"}, strict.straight),
    "flow": ({"int"}, {"int"}, strict.flow),
    "lists": ({"int", "ints"}, {"int", "none"}, strict.lists),
    "shelves": ({"int", "ints", "text", "shelf"}, {"int", "none", "bool", "pair"}, strict.shelves),
}
RULES = tuple(TAKES)
BINARY = {ast.Div: "/", ast.FloorDiv: "//", ast.Mod: "%", ast.Pow: "**", ast.LShift: "<<", ast.RShift: ">>",
          ast.BitOr: "|", ast.BitXor: "^", ast.BitAnd: "&", ast.MatMult: "@", **SIGNS}
#: The statements that no rule reads, with the phase and the words for them.
STATEMENTS = {
    ast.Try: ("statement", "try", "`try`"), ast.TryStar: ("statement", "try", "`try`"),
    ast.With: ("statement", "with", "`with`"), ast.Assert: ("statement", "assert", "`assert`"),
    ast.Break: ("statement", "break", "`break`"), ast.Continue: ("statement", "continue", "`continue`"),
    ast.Match: ("statement", "match", "`match`"), ast.Import: ("statement", "import-in-function", "an import"),
    ast.ImportFrom: ("statement", "import-in-function", "an import"),
    ast.Global: ("effect", "global", "`global`: the function changes the module"),
    ast.Nonlocal: ("effect", "nonlocal", "`nonlocal`: the function changes another one's name"),
    ast.ClassDef: ("file structure", "nested-class", "a class made in a function"),
    ast.AsyncFor: ("statement", "async", "`async for`"), ast.AsyncWith: ("statement", "async", "`async with`"),
}
EXPRESSIONS = {
    ast.BoolOp: ("boolean-operator", "`and` or `or`"), ast.IfExp: ("conditional-expression", "`a if c else b`"),
    ast.ListComp: ("comprehension", "a comprehension"), ast.SetComp: ("comprehension", "a comprehension"),
    ast.DictComp: ("comprehension", "a comprehension"), ast.GeneratorExp: ("comprehension", "a generator expression"),
    ast.Lambda: ("lambda", "a `lambda`"), ast.JoinedStr: ("f-string", "an f-string"),
    ast.Set: ("set-literal", "a set"), ast.Dict: ("dict-literal", "a dict"), ast.Tuple: ("tuple", "a tuple"),
    ast.Starred: ("starred", "a starred value"), ast.NamedExpr: ("named-expression", "`:=`"),
    ast.Yield: ("generator", "`yield`"), ast.YieldFrom: ("generator", "`yield from`"), ast.Await: ("async", "`await`"),
}


class Walk:
    """One function read for one rule. `todo` says of each name the paths that bind it: `None` after a return."""

    def __init__(self, fn, rule, functions, module):
        self.fn, self.rule, self.functions, self.module = fn, rule, functions, module
        self.found, self.kinds, self.loops, self.writes = [], {}, [], False
        self.params = [a.arg for a in fn.args.args]
        self.params_taken, self.results_taken, _ = TAKES[rule]

    def no(self, phase, code, node, says, stage="selector"):
        at = span(node) if hasattr(node, "lineno") else span(self.fn)
        self.found.append((phase, code, type(node).__name__, tuple(at), says, stage))
        return ANY

    # The signature

    def signature(self):
        fn, a = self.fn, self.fn.args
        if isinstance(fn, ast.AsyncFunctionDef):
            self.no("file structure", "async-function", fn, "`async def`")
        for nodes, code, says in [
                (fn.decorator_list, "decorator", "a decorator may replace the function"),
                (fn.type_params, "type-parameter", "a type parameter"),
                (a.defaults + [d for d in a.kw_defaults if d], "default", "a default value of a parameter"),
                (a.posonlyargs, "positional-only", "a positional-only parameter"),
                (a.kwonlyargs, "keyword-only", "a keyword-only parameter"),
                ([x for x in (a.vararg, a.kwarg) if x], "variadic", "`*args` or `**kwargs`")]:
            for node in nodes:
                self.no("file structure", code, node, says)
        fixed = FIXED | ({"str", "dict", "bool", "tuple"} if self.rule == "shelves" else set())
        for n, node in [(fn.name, fn)] + [(x.arg, x) for x in a.args]:
            if n in fixed:
                self.no("file structure", "name-capture", node, f"`{n}` has a fixed meaning in the rules")
        for x in a.args:
            if x.arg == fn.name:
                self.no("file structure", "name-capture", x, "a parameter with the name of the function")
        for x in a.args + a.posonlyargs + a.kwonlyargs + [y for y in (a.vararg, a.kwarg) if y]:
            text = ast.unparse(x.annotation) if x.annotation else None
            kind = self.kinds[x.arg] = KINDS.get(text, ANY)
            if text is None:
                self.no("annotation", "annotation-missing", x, f"`{x.arg}` has no annotation")
            elif kind == ANY:
                self.no("annotation", "annotation-unsupported", x, f"no rule has the type `{text}` of `{x.arg}`")
            elif kind not in self.params_taken:
                self.no("annotation", "annotation-of-another-rule", x, f"the type `{text}` of `{x.arg}`")
        if self.rule == "shelves" and "shelf" not in self.kinds.values():
            self.no("annotation", "no-dict", fn, "this rule needs a parameter that is a dict of lists")
        text = ast.unparse(fn.returns) if fn.returns else None
        self.result = RESULTS.get(text, ANY)
        if text is None:
            self.no("annotation", "result-annotation-missing", fn, "the result has no annotation")
        elif self.result == ANY:
            self.no("annotation", "result-annotation-unsupported", fn.returns, f"no rule has the result `{text}`")
        elif self.result not in self.results_taken:
            self.no("annotation", "result-annotation-of-another-rule", fn.returns, f"the result `{text}`")

    # Expressions: each gives the kind of its value, `ANY` once an obstacle has been said

    def need(self, node, kind, bound):
        got = self.expr(node, bound)
        if got not in (kind, ANY):
            self.no("expression", f"{got}-where-{kind}", node, f"{SAID[got]} where {SAID[kind]} is expected")
        return got

    def below(self, node, bound):
        for x in ast.iter_child_nodes(node):
            if isinstance(x, ast.comprehension):
                self.expr(x.iter, bound)
                for n in ast.walk(x.target):
                    if isinstance(n, ast.Name):
                        self.kinds.setdefault(n.id, ANY)
                for c in x.ifs:
                    self.test(c, bound)
            elif isinstance(x, ast.expr):
                self.expr(x, bound)
            elif isinstance(x, ast.keyword):
                self.expr(x.value, bound)
        return ANY

    def name(self, node, bound):
        x = node.id
        if x not in self.kinds:
            if x in self.functions:
                return self.no("expression", "function-as-value", node, f"the function `{x}` as a value")
            if x in self.module:
                return self.no("effect", "module-variable", node, f"`{x}` belongs to the module and may change")
            if hasattr(builtins, x):
                return self.no("law", f"builtin-{x}", node, f"no law is written for `{x}`")
            self.kinds[x] = ANY
            return self.no("missing fact", "unbound-name", node, f"nothing binds `{x}` before")
        if bound is not None and x not in bound and self.rule != "straight":
            self.no("certificate", "bound-on-some-paths", node, f"a path comes here without a value for `{x}`", "backend")
        return self.kinds[x]

    def expr(self, node, bound):
        match node:
            case ast.Constant(value=v):
                if type(v) is int:
                    return "int"
                if type(v) is str:
                    return "text" if self.rule == "shelves" else self.no("expression", "constant-str", node, "a text")
                return self.no("expression", f"constant-{type(v).__name__}", node, f"the constant `{ast.unparse(node)}`")
            case ast.Name():
                return self.name(node, bound)
            case ast.UnaryOp(ast.USub(), x):
                self.need(x, "int", bound)
                return "int"
            case ast.UnaryOp(ast.Not(), x):
                self.no("expression", "boolean-operator", node, "`not`")
                self.test(x, bound)
                return ANY
            case ast.UnaryOp(op, x):
                self.expr(x, bound)
                sign = "~" if isinstance(op, ast.Invert) else "+"
                return self.no("law", f"operator-unary-{sign}", node, f"no law is written for the unary `{sign}`")
            case ast.BinOp(x, op, y):
                sign = BINARY[type(op)]
                a, b = self.expr(x, bound), self.expr(y, bound)
                if type(op) not in SIGNS:
                    return self.no("law", f"operator-{sign}", node, f"no law is written for `{sign}`")
                for kind, at in ((a, x), (b, y)):
                    if kind not in ("int", ANY):
                        return self.no("law", f"operator-{sign}-on-{kind}", node, f"`{sign}` on {SAID[kind]}")
                return "int" if a == b else ANY
            case ast.Compare():
                self.test(node, bound)
                return self.no("expression", "comparison-as-value", node, "a comparison used as a value")
            case ast.Call():
                return self.call(node, bound)
            case ast.Subscript():
                return self.item(node, bound)
            case ast.List(es):
                for e in es:
                    self.expr(e, bound)
                return self.no("expression", "list-literal", node, "a list made inside an expression")
            case ast.Attribute(x, attr):
                self.expr(x, bound)
                return self.no("law", "attribute-read", node, f"no law says what `.{attr}` gives")
            case ast.Slice():
                self.below(node, bound)
                return self.no("law", "slice", node, "no law is written for a slice")
        if type(node) in EXPRESSIONS:
            code, says = EXPRESSIONS[type(node)]
            if isinstance(node, ast.Lambda):
                for a in node.args.args:
                    self.kinds.setdefault(a.arg, ANY)
                bound = None
            if isinstance(node, ast.BoolOp):
                for x in node.values:
                    self.test(x, bound)
            else:
                if isinstance(node, ast.NamedExpr):
                    self.kinds.setdefault(node.target.id, ANY)
                    bound = None
                if isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
                    bound = None
                    for g in node.generators:  # its targets are read before they are met in the tree
                        for n in ast.walk(g.target):
                            if isinstance(n, ast.Name):
                                self.kinds.setdefault(n.id, ANY)
                self.below(node, bound)
            return self.no("expression", code, node, says)
        self.below(node, bound)
        return self.no("expression", type(node).__name__, node, f"{type(node).__name__}")

    def item(self, node, bound):
        """`xs[k]`, as a value or as the place of an operation."""
        x, k = node.value, node.slice
        of = self.expr(x, bound)
        if isinstance(k, ast.Slice):
            return self.expr(k, bound)
        if of == "shelf":
            self.key(k, bound)
            return "ints"
        if of == "text":
            self.expr(k, bound)
            return self.no("law", "item-of-text", node, "no law is written for a character of a text")
        if of == ANY:
            self.expr(k, bound)
            return ANY
        if of == "rows" and self.rule == "straight" and not (isinstance(k, ast.Constant) and type(k.value) is int):
            self.expr(k, bound)
            self.no("expression", "row-not-constant", k, "an inner list at another place than a constant one")
            return "ints"
        self.need(k, "int", bound)
        if of == "rows":
            return "ints"
        if of != "ints":
            return self.no("expression", f"item-of-{of}", node, f"an item of {SAID[of]}")
        if not isinstance(x, ast.Name) and self.rule == "lists":
            self.no("expression", "place", node, "an item of a list that has no name")
        if self.rule == "straight":
            self.no("law", "item-of-list", node, "this rule has no law for an item of a list")
        return "int"

    def key(self, k, bound):
        if isinstance(k, ast.Constant) and type(k.value) is str:
            try:
                k.value.encode()
            except UnicodeEncodeError:
                self.no("expression", "key", k, "a key with a surrogate")
        else:
            self.need(k, "text", bound)

    def call(self, node, bound):
        f, args = node.func, node.args
        for k in node.keywords:
            self.no("expression", "keyword-argument", node, "an argument given by its name")
            self.expr(k.value, bound)
        if isinstance(f, ast.Attribute):
            on = self.expr(f.value, bound)
            for a in args:
                self.expr(a, bound)
            if f.attr == "append" and on in ("ints", "rows", ANY):
                return self.no("expression", "append-as-value", node, "the result of `append` used as a value")
            return self.no("law", f"method-{f.attr}", node, f"no law is written for the method `{f.attr}`")
        if not isinstance(f, ast.Name):
            self.below(node, bound)
            return self.no("missing fact", "called-expression", node, "nothing says what is called")
        if f.id in self.kinds:
            for a in args:
                self.expr(a, bound)
            return self.no("missing fact", "called-variable", node, f"nothing says which function `{f.id}` is")
        if f.id == "len" and "len" not in self.functions and len(args) == 1:
            of = self.expr(args[0], bound)
            if of in ("int", "none", "bool", "pair", "text"):
                self.no("law" if of == "text" else "expression", f"len-of-{of}", node, f"the length of {SAID[of]}")
            elif of == "ints" and self.rule == "lists" and not isinstance(args[0], ast.Name):
                self.no("expression", "place", args[0], "the length of a list that has no name")
            elif of == "rows" and self.rule == "straight" and not isinstance(args[0], ast.Name):
                self.no("expression", "place", args[0], "the length of a list that has no name")
            return "int"
        for a in args:
            if self.expr(a, bound) == "ints" and isinstance(a, ast.Name) and a.id not in self.params:
                self.no("effect", "local-list-escapes", a, f"`{a.id}` is passed to a function")
        if f.id == self.fn.name:
            return self.no("expression", "recursion", node, "the function calls itself")
        if f.id in self.functions:
            self.no("expression", "local-call", node, f"a call of `{f.id}`, a function of the same file")
            returns = self.functions[f.id].returns
            return KINDS.get(ast.unparse(returns), ANY) if returns else ANY
        if f.id in self.module:
            return self.no("missing fact", "called-name-of-module", node, f"`{f.id}` is not a function of the file")
        if hasattr(builtins, f.id):
            return self.no("law", f"builtin-{f.id}", node, f"no law is written for `{f.id}` here")
        return self.no("missing fact", "unknown-function", node, f"nothing says what `{f.id}` is")

    # Conditions

    def test(self, node, bound):
        match node:
            case ast.Compare(a, [op], [b]):
                if isinstance(op, (ast.In, ast.NotIn)):
                    of = self.expr(b, bound)
                    if of == "shelf" and self.rule == "shelves":
                        return self.key(a, bound)
                    self.expr(a, bound)
                    self.no("law", "in", node, "no law is written for `in` here")
                elif isinstance(op, (ast.Is, ast.IsNot)):
                    x, y = self.expr(a, bound), self.expr(b, bound)
                    if self.rule != "shelves" or not {x, y} <= {"ints", ANY}:
                        self.no("expression", "is", node, "`is`")
                else:
                    for x in (a, b):
                        kind = self.expr(x, bound)
                        if kind not in ("int", ANY):
                            self.no("law", f"comparison-of-{kind}", x, f"no law is written for `{RELATIONS[type(op)]}` on {SAID[kind]}")
            case ast.Compare(a, _, more):
                for x in (a, *more):
                    self.expr(x, bound)
                self.no("expression", "chained-comparison", node, "a chained comparison")
            case ast.BoolOp() | ast.UnaryOp(ast.Not(), _):
                self.expr(node, bound)
            case _:
                self.expr(node, bound)
                self.no("expression", "truth-value", node, "a condition that is not one comparison")

    # Statements: a block gives the names bound at its end, `None` when all its paths have returned

    def bind(self, node, kind, bound, stored=None):
        if not isinstance(node, ast.Name):
            code = {ast.Attribute: "attribute-write", ast.Subscript: "item-write"}.get(type(node))
            if code:
                self.below(node, bound)
                self.no("effect", code, node, f"a write at `{ast.unparse(node)}`")
            else:
                for n in ast.walk(node):
                    if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                        self.kinds.setdefault(n.id, ANY)
                        bound = bound | {n.id} if bound is not None else None
                self.no("statement", "tuple-target", node, "several names bound at once")
            return bound
        x = node.id
        if x == self.fn.name or x in FIXED:
            self.no("file structure", "name-capture", node, f"`{x}` is bound again")
        old = self.kinds.get(x)
        if old not in (None, ANY) and kind not in (old, ANY):
            self.no("missing fact", "two-types", node, f"`{x}` is {SAID[old]}, then {SAID[kind]}")
        elif kind == "ints" and self.rule == "lists" and x in self.params:
            self.no("effect", "parameter-rebound", node, f"the parameter `{x}` names another list")
        if old in (None, ANY):
            self.kinds[x] = kind if old is None else old
        return bound | {x} if bound is not None else None

    def block(self, body, bound, depth=0, top=False):
        for i, node in enumerate(body):
            last = i == len(body) - 1
            if bound is None and not getattr(self, "dead", False):
                self.dead = True
                self.no("certificate", "code-after-return", node, "nothing comes here", "backend")
            bound = self.statement(node, bound, last, depth, top)
        return bound

    def statement(self, node, bound, last, depth, top):
        straight = self.rule == "straight"
        if straight and not isinstance(node, (ast.Expr, ast.Return, ast.Raise)) and type(node) not in STATEMENTS:
            code = {ast.If: "branch", ast.For: "loop", ast.While: "loop", ast.Pass: "pass", ast.Delete: "delete"}
            self.no("statement", code.get(type(node), "assignment"), node, "this rule reads `append` and a last `return` or `raise`")
        match node:
            case ast.Pass():
                pass
            case ast.Return(None):
                self.no("statement", "bare-return", node, "`return` without a value")
                return None
            case ast.Return(x):
                self.returned(x, bound)
                if not last or (straight and not top):
                    self.no("statement", "return-not-last", node, "`return` is not the last statement of its block")
                if depth:
                    self.no("certificate", "return-in-loop", node, "`return` in a loop", "backend")
                return None
            case ast.Raise():
                self.raised(node, last and top, bound)
                return None
            case ast.Expr(ast.Constant(value=str())):
                self.no("statement", "docstring", node, "a text used as a statement")
            case ast.Expr(ast.Call(ast.Attribute(xs, "append"), [e], [])):
                self.append(node, xs, e, bound)
                if straight and last and top and self.result == "int":
                    self.no("statement", "end-without-return", node, "the function ends without a value")
            case ast.Expr(ast.Call(ast.Name(), _, _) as call):
                self.call(call, bound)
                self.fallback(node, "call-as-statement", "a call as a statement")
            case ast.Expr(x):
                self.expr(x, bound)
                self.fallback(node, "expression-statement", "an expression as a statement")
            case ast.Assign([ast.Tuple(xs)], ast.Tuple(es)) if self.rule == "lists" and len(xs) == len(es) and all(
                    isinstance(e, ast.Constant) and type(e.value) is int for e in es) and all(
                    isinstance(x, ast.Name) for x in xs):
                for x in xs:
                    bound = self.bind(x, "int", bound)
            case ast.Assign([x], e):
                return self.assign(node, x, e, None, bound)
            case ast.Assign(xs, e):
                kind = self.expr(e, bound)
                self.no("statement", "several-targets", node, "one value for several names")
                for x in xs:
                    bound = self.bind(x, kind, bound)
            case ast.AnnAssign(x, _, None, _):
                self.no("statement", "declaration", node, "a name declared without a value")
            case ast.AnnAssign(x, t, e, _):
                return self.assign(node, x, e, ast.unparse(t), bound)
            case ast.AugAssign(x, op, e):
                sign = BINARY[type(op)]
                if isinstance(x, ast.Name):
                    kind = self.name(x, bound)
                    if kind == "ints" and isinstance(op, ast.Add):
                        self.expr(e, bound)
                        self.no("effect", "list-changed-in-place", node, "`+=` on a list changes it for all its names")
                        return bound
                    got = self.expr(e, bound)
                    if type(op) not in SIGNS:
                        self.no("law", f"operator-{sign}", node, f"no law is written for `{sign}`")
                    else:
                        for k in (kind, got):
                            if k not in ("int", ANY):
                                self.no("law", f"operator-{sign}-on-{k}", node, f"`{sign}` on {SAID[k]}")
                                break
                else:
                    if type(op) not in SIGNS:
                        self.no("law", f"operator-{sign}", node, f"no law is written for `{sign}`")
                    self.expr(e, bound)
                    self.bind(x, ANY, bound)
            case ast.If(t, yes, no):
                self.test(t, bound)
                a, b = self.block(yes, bound, depth), self.block(no, bound, depth)
                return b if a is None else a if b is None else a & b
            case ast.While(t, inner, other):
                self.loop(node, other, bound, depth)
                self.test(t, bound)
                self.block(inner, bound, depth + 1)
                self.block(other, bound, depth)
            case ast.For(x, src, inner, other):
                self.loop(node, other, bound, depth)
                kind = self.source(src, bound)
                if isinstance(x, ast.Name) and bound is not None and x.id in bound:
                    self.no("certificate", "loop-target-bound", x, f"`{x.id}` has a value before the loop", "backend")
                inside = self.bind(x, kind, bound)
                self.keeps_target(x, src, inner)
                self.block(inner, inside, depth + 1)
                self.block(other, bound, depth)
            case ast.Delete(ts):
                for t in ts:
                    if isinstance(t, ast.Subscript) and self.expr(t.value, bound) == "shelf" and self.rule == "shelves" \
                            and len(ts) == 1:
                        self.key(t.slice, bound)
                    else:
                        if isinstance(t, ast.Subscript):
                            self.expr(t.slice, bound)
                        self.no("effect", "delete", node, f"`del {ast.unparse(t)}`")
            case ast.FunctionDef() | ast.AsyncFunctionDef():
                self.no("file structure", "nested-function", node, "a function made in another one: read by itself")
                self.kinds.setdefault(node.name, ANY)
                made = {x for x, k in self.kinds.items() if k == "ints" and x not in self.params}
                for n in ast.walk(node):
                    if isinstance(n, ast.Name) and n.id in made:
                        self.no("effect", "local-list-escapes", n, f"`{n.id}` is captured by a function")
                        break
                return bound | {node.name} if bound is not None else None
            case _ if type(node) in STATEMENTS:
                phase, code, says = STATEMENTS[type(node)]
                self.no(phase, code, node, says)
                return self.inside(node, bound, depth)
            case _:
                self.no("statement", type(node).__name__, node, f"{type(node).__name__}")
        return bound

    def inside(self, node, bound, depth):
        """The parts of a statement that no rule reads."""
        match node:
            case ast.Try(body, handlers, other, final) | ast.TryStar(body, handlers, other, final):
                self.block(body, bound, depth)
                for h in handlers:
                    if h.name:
                        self.kinds.setdefault(h.name, ANY)
                    self.block(h.body, bound, depth)
                self.block(other, bound, depth)
                self.block(final, bound, depth)
                return bound  # what is bound in it is told apart by no rule: see `paths`
            case ast.With(items, body) | ast.AsyncWith(items, body):
                for it in items:
                    self.expr(it.context_expr, bound)
                    if it.optional_vars:
                        self.bind(it.optional_vars, ANY, bound)
                self.block(body, bound, depth)
            case ast.Assert(t, _):
                self.test(t, bound)
            case ast.Match(x, cases):
                self.expr(x, bound)
                for c in cases:
                    for n in ast.walk(c.pattern):
                        for part in ("name", "rest"):
                            if isinstance(getattr(n, part, None), str):
                                self.kinds.setdefault(getattr(n, part), ANY)
                    self.block(c.body, None, depth)
            case ast.AsyncFor(x, src, body, _):
                self.expr(src, bound)
                self.bind(x, ANY, bound)
                self.block(body, None, depth)
        return bound

    def fallback(self, node, code, says):
        """A statement is refused by every rule, also where its value has been read without an obstacle."""
        if not any(o[5] == "selector" and tuple(o[3]) >= tuple(span(node))[:2] and tuple(o[3][:2]) <= tuple(span(node))[2:]
                   for o in self.found):
            self.no("statement", code, node, says)

    def assign(self, node, x, e, text, bound):
        kind = None
        if isinstance(e, ast.List) and self.rule != "flow":
            for a in e.elts:
                if self.rule == "lists" and isinstance(a, ast.Name) and self.kinds.get(a.id) == "ints" \
                        and a.id not in self.params:
                    self.no("effect", "local-list-escapes", a, f"`{a.id}` is stored in a list")
                else:
                    self.need(a, "int", bound)
            kind = "ints"
        if isinstance(x, ast.Subscript) and self.rule == "shelves" and self.kinds.get(
                getattr(x.value, "id", None)) == "shelf":
            if kind or self.expr(e, bound) not in ("ints", ANY):
                self.no("effect", "item-write", node, "a value that is not a list with a name, stored in a dict")
            self.key(x.slice, bound)
            return bound
        if kind is None:
            kind = self.expr(e, bound)
            if kind == "ints" and isinstance(x, ast.Name) and self.rule in ("lists", "flow"):
                self.no("effect", "list-second-name", node, "a list gets a second name")
            elif kind == "ints" and self.rule == "shelves" and not isinstance(e, (ast.Name, ast.Subscript)):
                self.no("effect", "list-second-name", node, "a list gets a second name")
            elif kind in ("rows", "shelf", "text") and self.rule != "straight":
                self.no("effect", f"{kind}-second-name", node, f"{SAID[kind]} gets a second name")
        if text is not None and self.rule != "straight":
            stated = KINDS.get(text, ANY)
            if stated == ANY or stated not in ("int", "ints"):
                self.no("annotation", "local-annotation-unsupported", node, f"no rule has a local of type `{text}`")
                kind = stated
            elif kind != ANY and stated != kind:
                self.no("missing fact", "two-types", node, f"`{ast.unparse(x)}` is said to be {SAID[stated]} and is {SAID[kind]}")
            elif stated == "ints" and self.rule in ("lists", "flow") and not isinstance(e, ast.List):
                self.no("annotation", "local-annotation-unsupported", node, "a list made otherwise than by a literal")
                kind = stated
            else:
                kind = stated
        return self.bind(x, kind, bound)

    def append(self, node, xs, e, bound):
        on = self.expr(xs, bound)
        if on == "rows":
            self.expr(e, bound)
            return self.no("effect", "list-stored-in-list", node, "a list is stored in another one")
        if on in ("int", "text", "shelf", "none"):
            self.expr(e, bound)
            return self.no("missing fact", f"append-to-{on}", node, f"`append` on {SAID[on]}")
        if on == "ints":
            if self.rule == "lists" and not isinstance(xs, ast.Name):
                self.no("expression", "place", xs, "`append` on a list that has no name")
            if not isinstance(xs, ast.Name) or xs.id in self.params:
                self.writes = True
        if on == ANY:
            self.expr(e, bound)
        elif self.need(e, "int", bound) == "ints" and isinstance(e, ast.Name) and e.id not in self.params:
            self.no("effect", "local-list-escapes", e, f"`{e.id}` is stored in a list")

    def returned(self, x, bound):
        if self.result == "bool" and self.rule == "shelves":
            return self.test(x, bound)
        if self.result == "pair" and self.rule == "shelves":
            if isinstance(x, ast.Tuple) and len(x.elts) == 2:
                self.need(x.elts[0], "int", bound)
                return self.test(x.elts[1], bound)
            self.expr(x, bound)
            return self.no("expression", "pair", x, "a pair that is not written as one")
        kind = self.expr(x, bound)
        if kind == "ints":
            made = isinstance(x, ast.Name) and x.id not in self.params
            self.no("effect", "local-list-escapes" if made else "list-returned", x, "a list is given back")
        elif kind in ("rows", "shelf", "text"):
            self.no("effect", f"{kind}-returned", x, f"{SAID[kind]} is given back")
        elif self.result == "none":
            self.no("statement", "value-in-none-function", x, "a value returned by a function said to return None")

    def raised(self, node, end, bound):
        if self.rule == "straight" and end and self.result == "none":
            match node:
                case ast.Raise(ast.Call(ast.Name("ValueError"), [ast.Constant(value=str() as text)], []), None):
                    try:
                        text.encode()
                        return
                    except UnicodeEncodeError:
                        pass
        self.no("statement", "raise", node, "`raise` other than a last `raise ValueError(\"...\")` in a function without result")

    def loop(self, node, other, bound, depth):
        self.loops.append(node)
        if self.rule == "shelves":
            self.no("statement", "loop", node, "this rule has no loop")
        if self.rule == "flow" and isinstance(node, ast.While):
            self.no("statement", "while", node, "this rule has no `while`")
        if other:
            self.no("statement", "loop-else", node, "`else` after a loop")
        if depth:
            self.no("certificate", "nested-loop", node, "a loop in a loop", "backend")

    def source(self, src, bound):
        """What a loop goes through; gives the kind of the items."""
        match src:
            case ast.Call(ast.Name("range"), args, []) if "range" not in self.kinds and len(args) == 1:
                self.need(args[0], "int", bound)
                return "int"
            case ast.Call(ast.Name("range"), args, _) if "range" not in self.kinds:
                for a in args:
                    self.expr(a, bound)
                self.no("law", "range-with-start", src, "no law is written for `range` with a start or a step")
                return "int"
        kind = self.expr(src, bound)
        if kind == "ints":
            if not isinstance(src, ast.Name):
                self.no("expression", "loop-source", src, "a loop over a list that has no name")
            elif self.rule == "flow":
                self.no("statement", "loop-over-list", src, "this rule has no loop over a list")
            return "int"
        if kind == "rows":
            self.no("law", "loop-over-rows", src, "no law is written for a loop over a list of lists")
            return "ints"
        if kind in ("text", "shelf", "int"):
            self.no("law", f"loop-over-{kind}", src, f"no law is written for a loop over {SAID[kind]}")
            return "text" if kind != "int" else ANY
        return ANY

    def keeps_target(self, x, src, inner):
        for n in inner:
            for m in ast.walk(n):
                if isinstance(m, ast.Name) and isinstance(m.ctx, ast.Store) and isinstance(x, ast.Name) and m.id == x.id:
                    self.no("certificate", "loop-target-changed", m, f"the loop changes its own `{x.id}`", "backend")
                if isinstance(src, ast.Name) and isinstance(m, ast.Call) and isinstance(m.func, ast.Attribute) \
                        and m.func.attr == "append" and isinstance(m.func.value, ast.Name) and m.func.value.id == src.id:
                    self.no("effect", "loop-changes-its-list", m, f"the loop over `{src.id}` appends to it: the list "
                            "that it reads grows", "backend")

    def run(self):
        self.signature()
        end = self.block(self.fn.body, set(self.kinds), top=True)
        if end is not None and self.result in ("int", "bool", "pair"):
            straight = self.rule == "straight"
            if not straight or not isinstance(self.fn.body[-1], ast.Expr):
                self.no("statement" if straight else "certificate", "end-without-return", self.fn.body[-1],
                        "a path ends without a value", "selector" if straight else "backend")
        if self.rule == "lists" and (self.writes or self.result == "none"):
            for node in self.loops:
                self.no("effect", "loop-in-heap-mode", node, "a loop in a function that writes for its caller")
        return self.found


def takes(rule, fn):
    """The answer of the rule itself: `None`, or the words of its refusal."""
    if isinstance(fn, ast.AsyncFunctionDef):
        return "async"
    try:
        if rule != "straight":  # `propose` tries the others after the signature has been looked at
            strict.signature(fn)
        TAKES[rule][2](fn)
    except Outside as why:
        return str(why) or "outside"
    return None


def look(fn, functions, module):
    """The obstacles of one function, each with the rules that it stops."""
    merged = {}
    for rule in RULES:
        found = Walk(fn, rule, functions, module).run()
        why = takes(rule, fn)
        if why is not None and not any(o[5] == "selector" for o in found):
            found.append(("statement", "unexplained", type(fn).__name__, tuple(span(fn)), f"the rule says: {why}", "selector"))
        if why is None:
            found = [o for o in found if o[5] == "backend"]
        for phase, code, node, at, says, stage in found:
            merged.setdefault((at, phase, code, stage), dict(
                phase=phase, code=code, function=fn.name, node=node, span=list(at), says=says, stage=stage,
                rules=[]))["rules"].append(rule)
    for o in merged.values():
        o["rules"] = list(dict.fromkeys(o["rules"]))
    return [merged[k] for k in sorted(merged, key=lambda k: (k[0], PHASES.index(k[1]), k[2]))]


def stops(obstacles, rule):
    return [o for o in obstacles if rule in o["rules"]]


def nearest(obstacles):
    """The rule with the fewest obstacles; the first one when several have as many."""
    rule = min(RULES, key=lambda r: len(stops(obstacles, r)))
    return dict(rule=rule, obstacles=len(stops(obstacles, rule)))


def counterfactual(fn, functions, module):
    """For each annotation that no rule has: would the body pass, were it one of those that a rule has? The other
    annotations that no rule has are tried with every type too. Only the text is read: no certificate is checked."""
    args = [a for a in fn.args.args if not a.annotation or ast.unparse(a.annotation) not in KINDS]
    places = [("parameter", a.arg) for a in args]
    if fn.returns is None or ast.unparse(fn.returns) not in RESULTS:
        places.append(("result", None))
    options = [list(KINDS) if what == "parameter" else list(RESULTS) for what, _ in places]
    if not places or len(places) > 4:
        return [dict(what=w, name=n, tried=False) for w, n in places]

    def with_types(types):
        other = copy.deepcopy(fn)
        for (what, name), text in zip(places, types):
            note = ast.parse(text, mode="eval").body
            if what == "result":
                other.returns = note
            else:
                next(a for a in other.args.args if a.arg == name).annotation = note
        return ast.fix_missing_locations(other)

    passing = {types: rules for types in itertools.product(*options)
               if (rules := [r for r in RULES if takes(r, with_types(types)) is None])}
    result = []
    for i, (what, name) in enumerate(places):
        would = {t: sorted({r for types, rules in passing.items() if types[i] == t for r in rules}, key=RULES.index)
                 for t in options[i]}
        result.append(dict(what=what, name=name, tried=True, would_pass={t: bool(r) for t, r in would.items()},
                           rules={t: r for t, r in would.items() if r}))
    if passing:
        first = next(iter(passing))
        result.append(dict(what="all", name=None, tried=True, types=dict(
            zip([n or "return" for _, n in places], first)), rules=passing[first]))
    else:  # what is left in the body, whatever the types are
        left = min(([o for o in stops(look(with_types(t), functions, module), r) if o["phase"] != "annotation"]
                    for t in itertools.product(*options) for r in RULES), key=len) if len(places) <= 2 else None
        result.append(dict(what="all", name=None, tried=True, types=None, rules=[],
                           left=sorted({o["code"] for o in left}) if left is not None else None))
    return result


def for_split(tree, name):
    """The first obstacle of the mode that splits a function with an interpreter (`split.py`); `None` if it takes it."""
    try:
        split.propose(tree, name)
    except Outside as why:
        return str(why)
    return None


def functions_of(tree):
    """Every function with its qualified name and what it is in; the methods and the inner ones too."""
    found = []

    def go(body, prefix, where):
        for n in body:
            if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)):
                found.append((prefix + n.name, n, where))
                go(n.body, f"{prefix}{n.name}.<locals>.", "function")
            elif isinstance(n, ast.ClassDef):
                go(n.body, f"{prefix}{n.name}.", "class")
            else:
                for part in ("body", "orelse", "finalbody"):
                    go(getattr(n, part, None) or [], prefix, where)
                for h in getattr(n, "handlers", []):
                    go(h.body, prefix, where)
    go(tree.body, "", "module")
    return found


def file_structure(tree):
    """What the selector refuses in the file as a whole."""
    found = []

    def no(code, node, says):
        found.append(dict(phase="file structure", code=code, function=None, node=type(node).__name__,
                          span=span(node) if hasattr(node, "lineno") else [1, 0, 1, 0], says=says, stage="selector",
                          rules=list(RULES)))
    seen = [n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if not seen:
        no("no-function", tree, "the file has no function at its top")
    elif len(seen) > 1:
        no("several-functions", seen[1], f"the file has {len(seen)} functions")
    names = [n.name for n in seen]
    for n in seen:
        if names.index(n.name) != seen.index(n):
            no("defined-twice", n, f"`{n.name}` is defined twice")
    for n in tree.body:
        if isinstance(n, ast.ClassDef):
            no("class", n, f"the class `{n.name}`")
        elif isinstance(n, (ast.Import, ast.ImportFrom)):
            no("import", n, "an import")
        elif n not in seen:
            no("statement-of-module", n, "a statement of the module that is no definition")
    return found


def for_calls(tree):
    """The two rules for a file of functions that call each other: their refusal, and one for each function, which are
    those of the second, that reads more."""
    rule, entry = "calls", calls.entries(tree)[0]
    try:
        typed, _ = calls.prepare(tree, entry, None, None, "rules")
        try:
            certificate, obligations, _ = calls.propose(typed, entry)
        except calls.Unjustified:
            raise
        except calls.Outside:
            rule = "blocks"
            certificate, obligations, _ = blocks.propose(typed, entry)
        why = None
    except calls.Untyped as no:
        certificate, obligations, why = None, no.obligations, f"argument-type-unjustified: {no}"
    except calls.Outside as no:
        certificate, obligations, why = None, [getattr(no, "obligation", None)], str(no)
    return dict(taken=why is None, rule=rule, why=why, entry=certificate and certificate["entry"],
                functions=calls.refusals(tree, blocks.Reading if rule == "blocks" else None),
                obligations=[o for o in obligations if o])


def diagnose(source, session=None):
    """The report on a module, `bytes` or `str`; versioned by `schema`. `session` adds the selector's answer."""
    data = source.encode("utf-8", "surrogatepass") if isinstance(source, str) else source
    report = dict(schema=SCHEMA, source=digest(data), rules=list(RULES), module=[], calls=None, functions=[], selector=None)
    try:
        tree = ast.parse(data.decode("utf-8"), feature_version=(3, 12))
    except (UnicodeError, SyntaxError) as why:
        report["module"].append(dict(phase="file structure", code="invalid-source", function=None, node="Module",
                                     span=[1, 0, 1, 0], says=str(why), stage="selector", rules=list(RULES)))
        return report
    try:
        tree = without_imports(data.decode("utf-8"), tree)[1]
    except Kept:
        pass
    with_texts_read(tree)
    report["module"] = file_structure(tree)
    functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    if len(functions) > 1:
        report["calls"] = for_calls(tree)
    module = {n.id for s in tree.body if not isinstance(s, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
              for n in ast.walk(s) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    module |= {n.name for n in tree.body if isinstance(n, ast.ClassDef)}
    for name, fn, where in functions_of(tree):
        obstacles = look(fn, functions, module)
        if where != "module":
            obstacles.insert(0, dict(
                phase="file structure", code="method" if where == "class" else "inner-function", function=fn.name,
                node=type(fn).__name__, span=span(fn), says=f"defined in a {where}", stage="selector",
                rules=list(RULES)))
        for o in obstacles:
            o["function"] = name
        report["functions"].append(dict(
            name=name, span=span(fn), obstacles=obstacles, nearest=nearest(obstacles),
            taken_by=[r for r in RULES if not any(o["stage"] == "selector" for o in stops(obstacles, r))],
            split=for_split(tree, name) if where == "module" else f"defined in a {where}",
            counterfactual=counterfactual(fn, functions, module)))
    if len(functions) == len(tree.body) == 1:  # what the selector tries when the rules for one function fail
        report["calls"] = for_calls(tree)
    if session is not None:
        info, _ = session.strict_candidate(data)
        report["selector"] = {k: info.get(k) for k in ("status", "reason", "detail", "rule", "mode", "error") if info.get(k)}
        if info["reason"] in ("certificate-refused", "failed-or-degraded"):
            error = info.get("error") or {}
            stage = error.get("stage", "translation") if isinstance(error, dict) else "translation"
            at = next((i for i, f in enumerate(report["functions"]) if f["name"] == info["name"]), 0)
            fn = functions[info["name"]]
            report["functions"][at]["obstacles"].append(dict(
                phase="certificate", code=f"refused-{stage}", function=fn.name, node=type(fn).__name__, span=span(fn),
                says=str(error.get("why") if isinstance(error, dict) else error)[:500], stage="backend",
                rules=[info["rule"] if info["rule"] in (*RULES, "calls", "blocks") else "straight"]))
    return report


def main(paths):
    """`python -m pastalean.diagnose FILE ...`: one JSON object, by file."""
    result = {}
    for path in paths:
        with open(path, "rb") as f:
            result[path] = diagnose(f.read())
    json.dump(result, sys.stdout, indent=1, ensure_ascii=True)
    print()


if __name__ == "__main__":
    main(sys.argv[1:])
