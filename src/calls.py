"""Functions of one file that call each other: the certificate, and the types that the inner calls need.

Like the rest of `strict.py` this only proposes: the backend reads every function again from the IR and refuses any
difference (`PastaLean/PyVerify/Strict/CallsTask.lean`). What is decided here is which fact meets which obligation
(`settle`), and which types the facts give to parameters that have none in the text (`prepare`): see `docs/facts.md`.
"""
import ast
import copy

from .strict import FIXED, SIGNS, TYPES, Outside, signature, span

FACTS_SCHEMA = 1
CONCLUSIONS = {"int": "exact-int", "ints": "live-int-list", "rows": "live-list-of-int-lists"}
#: What is asked of an argument; no fact of a file gives a truth value.
ASKED = {**CONCLUSIONS, "bool": "exact-bool", "flags": "live-list-of-bools"}
#: The facts of the entry besides the types of its parameters, in the order of `CallsTask.lean`.
ORDER = ("builtin-len", "builtin-ValueError", "append-succeeds", "allocation-unobserved", "functions-kept", "calls-succeed")
RESULTS = {"int": "int", "list[int]": "ints", "None": None}


class Unjustified(Outside):
    """An argument of an inner call whose type nothing says; `obligation` is what was asked."""

    def __init__(self, why, obligation):
        super().__init__(why)
        self.obligation = obligation


class Untyped(Outside):
    """Calls that give no type to a parameter without annotation; `obligations` are all those of the file."""

    def __init__(self, why, obligations):
        super().__init__(why)
        self.obligations = obligations


class Disagree(Untyped):
    """Calls whose facts give two types to one parameter."""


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


def roots_of(functions):
    """The functions that no other one of the file calls."""
    return [n for n in functions if not any(n in called(f, functions) for m, f in functions.items() if m != n)]


def entries(tree):
    """The functions that the file is for, when it does not say which: `None` alone when there is one, or none."""
    roots = roots_of({n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)})
    return roots if len(roots) > 1 else [None]


def entry_of(functions, entry=None):
    """The function that the file is for: the one asked for, else the only one that no other calls."""
    roots = roots_of(functions)
    if entry is None and len(roots) != 1:
        raise Outside("entry-not-unique: " + ", ".join(roots))
    if entry is not None and entry not in functions:
        raise Outside(f"no function {entry}")
    return entry or roots[0]


def functions_of(tree, entry=None):
    """The functions of the file, each after those that it calls, and the entry."""
    functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    if len(functions) != len(tree.body):
        raise Outside("a function defined twice" if all(isinstance(n, ast.FunctionDef) for n in tree.body)
                      else "a statement that is not a function")
    entry = entry_of(functions, entry)
    return {fn.name: fn for fn in ordered(functions)}, entry


def obligation(caller, node, callee, i, parameter, conclusion):
    return dict(id=f"{caller}@{node.lineno}:{node.col_offset}/{i}", function=caller, call=span(node), callee=callee,
                parameter=parameter, index=i, argument=span(node.args[i]), conclusion=conclusion)


def with_type(node, text):
    """`node`, an annotation made of `text`; it stands where `node` is, since it is nowhere in the source."""
    made = ast.parse(text, mode="eval").body
    for n in ast.walk(made):
        ast.copy_location(n, node)
    return made


def missing_types(ids):
    return "; ".join(f"{o['id']}: " + (o["conclusion"] or f"no type for `{o['parameter']}` of `{o['callee']}`") for o in ids)


def prepare(tree, entry, facts, source, types):
    """The tree with the types that verified facts give to the parameters without annotation, and what was given.

    Nothing is inferred: each call must have its own fact, and all of them the same conclusion. The tree that comes in is
    not changed. A wrong fact admits nothing: `propose` and the backend read the file with these types as if they were
    written, and every argument must have the type of its parameter."""
    functions, entry = functions_of(tree, entry)
    bare = {(n, i) for n, f in functions.items() for i, a in enumerate(f.args.args) if a.annotation is None}
    if not bare:
        return tree, []
    for fn in functions.values():
        signature(fn)
    if lost := [functions[n].args.args[i].arg for n, i in sorted(bare) if n == entry]:
        raise Outside("entry-type-missing: " + ", ".join(f"`{x}` of `{entry}`" for x in lost))
    asked = []
    for name, fn in functions.items():
        for node in ast.walk(fn):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in functions:
                params = functions[node.func.id].args.args
                if node.keywords or len(node.args) != len(params):
                    raise Outside("number of arguments")
                asked += [obligation(name, node, node.func.id, i, p.arg, CONCLUSIONS.get(
                    TYPES.get(ast.unparse(p.annotation))) if p.annotation else None) for i, p in enumerate(params)]
    asked.sort(key=lambda o: (list(functions).index(o["function"]), o["call"][:2], o["index"]))
    for o in asked:
        o["declared"] = (o["callee"], o["index"]) not in bare
    if unmet := settle(asked, facts, source, types):
        raise Untyped(missing_types(unmet), asked)
    given, tree = [], copy.deepcopy(tree)
    typed = {n.name: n for n in tree.body}
    for name, i in sorted(bare, key=lambda p: (list(functions).index(p[0]), p[1])):
        sites = [o for o in asked if (o["callee"], o["index"]) == (name, i)]
        a = typed[name].args.args[i]
        if not sites:
            raise Untyped(f"no call gives a type to `{a.arg}` of `{name}`", asked)
        if len({o["conclusion"] for o in sites}) > 1:
            raise Disagree("; ".join(f"{o['id']}: {o['conclusion']}" for o in sites), asked)
        said = sites[0]["conclusion"]
        kind = next(k for k, c in CONCLUSIONS.items() if c == said)
        a.annotation = with_type(a, next(t for t, k in TYPES.items() if k == kind))
        given.append(dict(function=name, parameter=a.arg, index=i, conclusion=said, type=ast.unparse(a.annotation),
                          obligations=[o["id"] for o in sites]))
    return tree, given


class Reading:
    """One function, numbered as `Calls.Fn`: the text of its body, its writes, the obligations of its calls."""

    results, types = RESULTS, TYPES

    def __init__(self, fn, before, module):
        self.fn, self.before, self.module = fn, before, module
        self.names = signature(fn)
        self.kinds = {a.arg: self.types.get(ast.unparse(a.annotation)) if a.annotation else None for a in fn.args.args}
        if None in self.kinds.values() or fn.returns and ast.unparse(fn.returns) not in self.results:
            raise Outside("type")
        if set(self.names) & module:
            raise Outside("name-capture")
        self.params = [self.kinds[n] for n in self.names]
        self.arguments = list(self.names)
        # Without annotation, the last statement says what the result is.
        self.result = self.results[ast.unparse(fn.returns)] if fn.returns else "?"
        self.writes, self.obligations, self.seen = [], [], set()
        self.loops = False
        self.body = self.steps(fn.body)
        if self.result == "?":
            self.result = None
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
        if None in g.params:        # only `refusals` reads a call of such a function
            raise Outside(f"no type for a parameter of `{node.func.id}`")
        self.seen |= {"functions-kept", "calls-succeed"}
        asked = [obligation(self.fn.name, node, node.func.id, i, x, ASKED[k])
                 for i, (x, k) in enumerate(zip(g.arguments, g.params))]
        self.obligations += asked
        said = ""
        for a, k, o in zip(node.args, g.params, asked):
            if isinstance(a, ast.Starred):
                raise Outside("Starred")
            if self.kind(a) != k:
                raise Unjustified(f"{o['id']}: {o['conclusion']}", o)
            said += (self.integer(a) if k == "int" else self.list(a) if k == "ints" else
                     self.truth(a) if k == "bool" else self.slot(a, k)) + ", "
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
                    if self.result == "?" and self.kind(x) in ("int", "ints"):
                        self.result = self.kind(x)
                    if self.kind(x) != self.result:
                        raise Outside("Return")
                    said += f"return {self.integer(x) if self.result == 'int' else self.list(x)}; "
                    ends = True
                case ast.Raise(ast.Call(ast.Name("ValueError"), [ast.Constant(value=str() as text)], []), None) \
                        if last and self.result in (None, "?"):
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
        if self.result not in (None, "?") and not ends:
            raise Outside("end-without-return")
        return said


def propose(tree, entry=None, rule="calls", reading=None, order=ORDER):
    """The certificate of a file of functions, the obligations of its inner calls, and the readings. `reading` reads one
    function, `order` is that of the facts besides the types of the parameters: `blocks.py` has its own."""
    functions, entry = functions_of(tree, entry)
    if functions[entry].returns is None:
        raise Outside(f"entry-type-missing: the result of `{entry}`")
    before = {}
    for fn in functions.values():
        before[fn.name] = (reading or Reading)(fn, dict(before), set(functions))
    main = before[entry]
    facts = [[ASKED[k], i] for i, k in enumerate(main.params)]
    seen = set().union(*(r.seen for r in before.values()))
    facts += [[f] for f in order if f in seen]
    obligations = [o for r in before.values() for o in r.obligations]
    return dict(rule=rule, mode="heap", entry=entry, functions=[[n, r.body, r.writes] for n, r in before.items()],
                facts=facts, obligations=[[o["id"], o["callee"], o["parameter"], o["conclusion"], *o["argument"][:2]]
                                          for o in obligations]), obligations, before


def with_results(tree, readings):
    """The tree with the result of each function that has no annotation for it, as `propose` read it."""
    if all(fn.returns for fn in tree.body):
        return tree, []
    tree, given = copy.deepcopy(tree), []
    for fn in tree.body:
        if fn.returns is None:
            text = next(t for t, k in readings[fn.name].results.items() if k == readings[fn.name].result)
            fn.returns = with_type(fn, text)
            given.append(dict(function=fn.name, type=text))
    return tree, given


class Declared:
    """What the text of a function says to its callers, whatever is in its body."""

    def __init__(self, fn):
        self.arguments = [a.arg for a in fn.args.args]
        self.params = [TYPES.get(ast.unparse(a.annotation)) if a.annotation else None for a in fn.args.args]
        self.result = RESULTS.get(ast.unparse(fn.returns)) if fn.returns else None
        self.loops = any(isinstance(n, ast.For) for n in ast.walk(fn))


def refusals(tree, reading=None):
    """For each function of the file, why this rule does not read it, or `None`; the others are taken as they declare
    themselves. For `diagnose`: the selector stops at the first."""
    functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    declared = {n: Declared(f) for n, f in functions.items()}
    try:
        order = {f.name: f for f in ordered(functions)}
    except Outside:
        order = functions
    found = {}
    for name, fn in order.items():
        try:
            declared[name].result = (reading or Reading)(fn, declared, set(functions)).result
            found[name] = "recursion" if name in called(fn, functions) else None
        except Outside as why:
            found[name] = str(why)
    return {n: found[n] for n in functions}


def settle(obligations, facts, source, types):
    """Who meets each obligation: `by` is `fact`, `rule` or `None`. A fact that is not one of these is refused. Where the
    parameter has no annotation (`declared` is false) only a fact does, and it gives the conclusion."""
    asked = {o["id"]: o for o in obligations}
    met, said = {}, {}
    if facts is not None:
        if not isinstance(facts, dict) or facts.get("schema") != FACTS_SCHEMA or not isinstance(facts.get("facts"), list):
            raise FactRefused("the list of facts has another schema")
        if more := sorted(map(str, set(facts) - {"schema", "facts"})):
            raise FactRefused(f"the list of facts has another schema: {', '.join(more)}")
        for f in facts["facts"]:
            if not isinstance(f, dict):
                raise FactRefused("a fact that is no object")
            name = f.get("obligation")
            # What this reader does not know may be a condition: it is never passed over.
            if more := sorted(map(str, set(f) - {"obligation", "conclusion", "source", "status", "certificate"})):
                raise FactRefused(f"{name}: unknown field {', '.join(more)}")
            if f.get("source") != source:
                raise FactRefused(f"{name}: about another source")
            if not isinstance(name, str) or name not in asked:
                raise FactRefused(f"{name}: no such obligation")
            if not asked[name]["declared"]:
                if f.get("status") == "verified" and f.get("conclusion") not in CONCLUSIONS.values():
                    raise FactRefused(f"{name}: says {f.get('conclusion')}, which is no type of this rule")
                if name in met and f.get("status") == "verified" and f["conclusion"] != said[name]:
                    raise FactRefused(f"{name}: says {said[name]} and {f['conclusion']}")
            elif f.get("conclusion") != asked[name]["conclusion"]:
                raise FactRefused(f"{name}: says {f.get('conclusion')} where {asked[name]['conclusion']} is asked")
            if f.get("status") not in ("verified", "unverified"):
                raise FactRefused(f"{name}: status")
            if f["status"] == "verified":
                if not f.get("certificate"):
                    raise FactRefused(f"{name}: verified, and no certificate is named")
                met.setdefault(name, f["certificate"])
                said[name] = f["conclusion"]
    for o in obligations:
        o["by"] = "fact" if o["id"] in met else "rule" if types == "rules" and o["declared"] else None
        if o["id"] in met:
            o["conclusion"] = said[o["id"]]
            o["certificate"] = met[o["id"]]
    return [o for o in obligations if o["by"] is None]
