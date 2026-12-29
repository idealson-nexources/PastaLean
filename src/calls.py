"""Functions of one file that call each other: the certificate, and the types that the inner calls need.

Like the rest of `strict.py` this only proposes: the backend reads every function again from the IR and refuses any
difference (`PastaLean/PyVerify/Strict/CallsTask.lean`). What is decided here is `settle`: which fact meets which
obligation (`docs/facts.md`).
"""
import ast

from .strict import FIXED, SIGNS, TYPES, Outside, signature, span

FACTS_SCHEMA = 1
CONCLUSIONS = {"int": "exact-int", "ints": "live-int-list", "rows": "live-list-of-int-lists"}
RESULTS = {"int": "int", "list[int]": "ints", "None": None}


class Unjustified(Outside):
    """An argument of an inner call whose type nothing says; `obligation` is what was asked."""

    def __init__(self, why, obligation):
        super().__init__(why)
        self.obligation = obligation


class FactRefused(Exception):
    """A fact that is not about this source, or does not say what an obligation asks."""


def called(fn, names):
    return {n.func.id for n in ast.walk(fn) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in names}


def ordered(functions):
    """The functions, each after those that it calls; no such order when there is recursion."""
    left, done = dict(functions), []
    while left:
        ready = next((n for n, f in left.items() if not called(f, left)), None)
        if ready is None:
            raise Outside("recursion")
        done.append(left.pop(ready))
    return done


def entry_of(functions, entry=None):
    """The function that the file is for: the one asked for, else the only one that no other calls."""
    roots = [n for n in functions if not any(n in called(f, functions) for m, f in functions.items() if m != n)]
    if entry is None and len(roots) != 1:
        raise Outside("entry-not-unique: " + ", ".join(roots))
    if entry is not None and entry not in functions:
        raise Outside(f"no function {entry}")
    return entry or roots[0]


class Reading:
    """One function, numbered as `Calls.Fn`: the text of its body, its writes, the obligations of its calls."""

    def __init__(self, fn, before, module):
        self.fn, self.before, self.module = fn, before, module
        self.names = signature(fn)
        self.kinds = {a.arg: TYPES.get(ast.unparse(a.annotation)) if a.annotation else None for a in fn.args.args}
        if None in self.kinds.values() or fn.returns is None or ast.unparse(fn.returns) not in RESULTS:
            raise Outside("type")
        if set(self.names) & module:
            raise Outside("name-capture")
        self.params = [self.kinds[n] for n in self.names]
        self.arguments = list(self.names)
        self.result = RESULTS[ast.unparse(fn.returns)]
        self.writes, self.obligations, self.seen = [], [], set()
        self.loops = False
        self.body = self.steps(fn.body)
        if self.loops and called(fn, before):
            raise Outside("loop-with-calls")

    def kind(self, node):
        match node:
            case ast.Name(x):
                if x not in self.kinds:
                    raise Outside(f"unbound name {x}")
                return self.kinds[x]
            case ast.List():
                return "ints"
            case ast.Subscript(ast.Name() as x, _) if self.kind(x) == "rows":
                return "ints"
            case ast.Call(ast.Name("len")):
                return "int"
            case ast.Call(ast.Name(f)) if f in self.before:
                return self.before[f].result
        return "int"

    def slot(self, node, kind):
        if not isinstance(node, ast.Name) or self.kind(node) != kind:
            raise Outside("name-or-type")
        return f"v{self.names.index(node.id)}"

    def integer(self, node):
        match node:
            case ast.Constant(value=n) if type(n) is int:
                return str(n)
            case ast.Name():
                return self.slot(node, "int")
            case ast.UnaryOp(ast.USub(), x):
                return f"(-{self.integer(x)})"
            case ast.BinOp(x, op, y) if type(op) in SIGNS:
                return f"({self.integer(x)} {SIGNS[type(op)]} {self.integer(y)})"
            case ast.Call(ast.Name("len"), [x], []):
                self.seen.add("builtin-len")
                if isinstance(x, ast.Name) and self.kind(x) == "rows":
                    return f"len({self.slot(x, 'rows')})"
                return f"len({self.list(x)})"
            case ast.Subscript(xs, k) if not isinstance(k, ast.Slice) and not isinstance(xs, ast.List):
                return f"{self.list(xs)}[{self.integer(k)}]"
            case ast.Call(ast.Name(f), _, []) if f in self.before and self.before[f].result == "int":
                return self.call(node)
        raise Outside(type(node).__name__)

    def list(self, node):
        match node:
            case ast.Name():
                return self.slot(node, "ints")
            case ast.Subscript(rows, k) if not isinstance(k, ast.Slice):
                return f"{self.slot(rows, 'rows')}[{self.integer(k)}]"
            case ast.List(es):
                self.seen.add("allocation-unobserved")
                return f"[{''.join(self.integer(e) + ', ' for e in es)}]"
            case ast.Call(ast.Name(f), _, []) if f in self.before and self.before[f].result == "ints":
                return self.call(node)
        raise Outside(type(node).__name__)

    def call(self, node):
        if not isinstance(node.func, ast.Name) or node.func.id not in self.before or node.keywords:
            raise Outside("Call")
        g = self.before[node.func.id]
        if g.loops:
            raise Outside("call-of-a-loop")
        if len(node.args) != len(g.params):
            raise Outside("number of arguments")
        self.seen |= {"functions-kept", "calls-succeed"}
        asked = [dict(id=f"{self.fn.name}@{node.lineno}:{node.col_offset}/{i}", function=self.fn.name, call=span(node),
                      callee=node.func.id, parameter=x, index=i, argument=span(a), conclusion=CONCLUSIONS[k])
                 for i, (a, x, k) in enumerate(zip(node.args, g.arguments, g.params))]
        self.obligations += asked
        said = ""
        for a, k, o in zip(node.args, g.params, asked):
            if isinstance(a, ast.Starred):
                raise Outside("Starred")
            if self.kind(a) != k:
                raise Unjustified(f"{o['id']}: {o['conclusion']}", o)
            said += (self.integer(a) if k == "int" else self.list(a) if k == "ints" else self.slot(a, "rows")) + ", "
        return f"f{list(self.before).index(node.func.id)}({said})"

    def bind(self, node, kind):
        if not isinstance(node, ast.Name) or node.id in self.module or node.id in FIXED:
            raise Outside("target")
        if self.kinds.setdefault(node.id, kind) != kind:
            raise Outside("type of a local")
        if node.id not in self.names:
            self.names.append(node.id)
        return f"v{self.names.index(node.id)}"

    def steps(self, body):
        said, ends = "", False
        for i, node in enumerate(body):
            last = i == len(body) - 1
            match node:
                case ast.Pass():
                    pass
                case ast.Return(x) if x is not None and last and self.result is not None:
                    if self.kind(x) != self.result:
                        raise Outside("Return")
                    said += f"return {self.integer(x) if self.result == 'int' else self.list(x)}; "
                    ends = True
                case ast.Raise(ast.Call(ast.Name("ValueError"), [ast.Constant(value=str() as text)], []), None) \
                        if last and self.result is None:
                    try:
                        text.encode()
                    except UnicodeEncodeError:
                        raise Outside("message") from None
                    self.seen.add("builtin-ValueError")
                    said += f"raise ValueError {text}; "
                case ast.Assign([x], e) | ast.AnnAssign(x, _, e, 1) if e is not None:
                    kind = self.kind(e)
                    if kind not in ("int", "ints"):
                        raise Outside("type of a local")
                    if isinstance(node, ast.AnnAssign) and TYPES.get(ast.unparse(node.annotation)) != kind:
                        raise Outside("type of a local")
                    e = self.integer(e) if kind == "int" else self.list(e)
                    said += f"{self.bind(x, kind)} = {e}; "
                case ast.AugAssign(x, op, e) if type(op) in SIGNS:
                    x = self.slot(x, "int")
                    said += f"{x} = ({x} {SIGNS[type(op)]} {self.integer(e)}); "
                case ast.Expr(ast.Call(ast.Attribute(ast.Name() | ast.Subscript() as xs, "append"), [e], [])):
                    self.seen.add("append-succeeds")
                    xs = self.list(xs)
                    self.writes.append(xs)
                    said += f"{xs}.append({self.integer(e)}); "
                case ast.For(ast.Name(x) as target, ast.Name() | ast.Subscript() as xs, inside, [], None):
                    # Nothing says that a loop ends: its function calls nothing and nothing calls it.
                    if x in self.kinds:
                        raise Outside("target")
                    self.loops = True
                    self.seen.add("append-succeeds")
                    xs = self.list(xs)
                    said += f"for {self.bind(target, 'int')} in {xs}: ["
                    for turn in inside:
                        match turn:
                            case ast.Pass():
                                pass
                            case ast.Expr(ast.Call(ast.Attribute(ast.Name() | ast.Subscript() as ys, "append"), [e], [])):
                                ys = self.list(ys)
                                self.writes.append(ys)
                                said += f"{ys}.append({self.integer(e)}); "
                            case _:
                                raise Outside(f"in a loop: {type(turn).__name__}")
                    said += "]; "
                    del self.kinds[x]  # Python may have bound it, or not.
                case ast.Expr(ast.Call(ast.Name(f)) as call) if f in self.before:
                    said += f"{self.call(call)}; "
                case _:
                    raise Outside(type(node).__name__)
        if self.result is not None and not ends:
            raise Outside("end-without-return")
        return said


def propose(tree, entry=None):
    """The certificate of a file of functions, and the obligations of its inner calls."""
    functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    if len(functions) != len(tree.body):
        raise Outside("a function defined twice" if all(isinstance(n, ast.FunctionDef) for n in tree.body)
                      else "a statement that is not a function")
    entry = entry_of(functions, entry)
    before = {}
    for fn in ordered(functions):
        before[fn.name] = Reading(fn, dict(before), set(functions))
    main = before[entry]
    facts = [[CONCLUSIONS[k], i] for i, k in enumerate(main.params)]
    seen = set().union(*(r.seen for r in before.values()))
    facts += [[f] for f in ("builtin-len", "builtin-ValueError", "append-succeeds", "allocation-unobserved",
                            "functions-kept", "calls-succeed") if f in seen]
    obligations = [o for r in before.values() for o in r.obligations]
    return dict(rule="calls", mode="heap", entry=entry, functions=[[n, r.body, r.writes] for n, r in before.items()],
                facts=facts, obligations=[[o["id"], o["callee"], o["parameter"], o["conclusion"], *o["argument"][:2]]
                                          for o in obligations]), obligations


class Declared:
    """What the text of a function says to its callers, whatever is in its body."""

    def __init__(self, fn):
        self.arguments = [a.arg for a in fn.args.args]
        self.params = [TYPES.get(ast.unparse(a.annotation)) if a.annotation else None for a in fn.args.args]
        self.result = RESULTS.get(ast.unparse(fn.returns)) if fn.returns else None
        self.loops = any(isinstance(n, ast.For) for n in ast.walk(fn))


def refusals(tree):
    """For each function of the file, why this rule does not read it, or `None`; the others are taken as they declare
    themselves. For `diagnose`: the selector stops at the first."""
    functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    declared = {n: Declared(f) for n, f in functions.items()}
    found = {}
    for name, fn in functions.items():
        try:
            Reading(fn, declared, set(functions))
            found[name] = "recursion" if name in called(fn, functions) else None
        except Outside as why:
            found[name] = str(why)
    return found


def settle(obligations, facts, source, types):
    """Who meets each obligation: `by` is `fact`, `rule` or `None`. A fact that is not one of these is refused."""
    asked = {o["id"]: o for o in obligations}
    met = {}
    if facts is not None:
        if not isinstance(facts, dict) or facts.get("schema") != FACTS_SCHEMA or not isinstance(facts.get("facts"), list):
            raise FactRefused("the list of facts has another schema")
        for f in facts["facts"]:
            if not isinstance(f, dict):
                raise FactRefused("a fact that is no object")
            name = f.get("obligation")
            if f.get("source") != source:
                raise FactRefused(f"{name}: about another source")
            if not isinstance(name, str) or name not in asked:
                raise FactRefused(f"{name}: no such obligation")
            if f.get("conclusion") != asked[name]["conclusion"]:
                raise FactRefused(f"{name}: says {f.get('conclusion')} where {asked[name]['conclusion']} is asked")
            if f.get("status") not in ("verified", "unverified"):
                raise FactRefused(f"{name}: status")
            if f["status"] == "verified":
                if not f.get("certificate"):
                    raise FactRefused(f"{name}: verified, and no certificate is named")
                met.setdefault(name, f["certificate"])
    for o in obligations:
        o["by"] = "fact" if o["id"] in met else "rule" if types == "rules" else None
        if o["id"] in met:
            o["certificate"] = met[o["id"]]
    return [o for o in obligations if o["by"] is None]
