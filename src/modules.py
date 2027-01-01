"""A file that takes functions of other files, by `from m import f` or by `import m` and `m.f(x)`: the texts are put together as the functions of one
file, which `strict.py` then reads, translates and proves as any other (`docs/modules.md`).

A summary gives the types that the other file does not write, and nothing else: the body is read again with these types,
by the proposer and by the backend, so a wrong summary admits nothing. That Python imports these very texts, and that
nobody writes in the modules, is supposed and said in the answer."""
import ast
import copy
import io
import re
import sys
import tokenize
import warnings

from . import calls
from .strict import RESULT_KINDS, TYPES, decoded, digest

SCHEMA = 1
FIELDS = {"module", "function", "source", "code", "consumer", "arguments", "result", "writes", "appends", "cuts", "returns",
          "entry", "assumed", "status", "certificate"}
ARGUMENTS = set(calls.CONCLUSIONS.values())
#: What a method does to its list.
EFFECTS = {"append": "appends", "pop": "cuts", "remove": "cuts"}


class Refused(Exception):
    def __init__(self, reason, detail):
        super().__init__(detail)
        self.reason, self.detail = reason, detail


def parsed(source, what):
    try:
        text = decoded(source)
        if "\r" in text:
            raise SyntaxError("lines that end with a carriage return")
        # Some faults are found after the tree is made: `break` out of a loop, an argument given twice.
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            compile(text, what, "exec", dont_inherit=True)
        return text, ast.parse(text, feature_version=(3, 12))
    except (UnicodeError, SyntaxError, ValueError):
        raise Refused("invalid-source", what) from None
    except (RecursionError, MemoryError):
        raise Refused("invalid-source", f"{what}: too deep") from None


def plain(names, where):
    """Names that Python uses itself, or that the annotations are made of."""
    for n in names:
        if n.startswith("__") or n in ("int", "list", "bool"):
            raise Refused("name-bound-twice", f"{where}: {n}")


def functions_only(tree, module):
    """The functions of a module that does nothing else, and runs nothing when they are made."""
    found = {}
    for n in tree.body:
        if not isinstance(n, ast.FunctionDef):
            raise Refused("module-does-more", f"{module}:{n.lineno}: a statement that is not a function")
        words = [a.annotation for a in ast.walk(n.args) if isinstance(a, ast.arg) and a.annotation] + [n.returns] * bool(n.returns)
        if n.decorator_list or n.args.defaults or any(n.args.kw_defaults) or n.type_params or any(
                ast.unparse(w) not in {*TYPES, "bool", "list[bool]", "None"} for w in words):
            raise Refused("module-does-more", f"{module}:{n.lineno}: `{n.name}` runs something when it is made")
        if n.name in found:
            raise Refused("name-bound-twice", f"{module}: {n.name}")
        if any(isinstance(m, (ast.Global, ast.Import, ast.ImportFrom)) for m in ast.walk(n)):
            raise Refused("module-does-more", f"{module}:{n.lineno}: `{n.name}` has a `global` or an import")
        found[n.name] = n
    plain(found, module)
    return found


def bound_in(node):
    """The names that this node binds or declares: Python keeps each as a text, or as one of a list of texts, in `def`, an argument, `except … as`,
    `case`, `global`. A `Name`, the name of an attribute and that of a keyword are none of them."""
    if isinstance(node, (ast.Name, ast.Constant, ast.Attribute, ast.keyword, ast.alias, ast.ImportFrom)):
        return set()
    return {v for _, x in ast.iter_fields(node) for v in (x if isinstance(x, list) else [x]) if isinstance(v, str)}


def names(fn):
    """The names that are read or bound in a function, but for its own."""
    return {n.id for n in ast.walk(fn) if isinstance(n, ast.Name)}.union(*(bound_in(n) for n in ast.walk(fn) if n is not fn))


def written_in(tree):
    """Every name that stands in a file, whatever it is there: a variable, a function, an argument, an import, a module, an attribute."""
    found = set()
    for n in ast.walk(tree):
        found |= {v for _, x in ast.iter_fields(n) for v in (x if isinstance(x, list) else [x]) if isinstance(v, str)} if not isinstance(n, ast.Constant) else set()
    return found


def imports_of(tree, module=None):
    """`{name here: (module, name there)}` for the imports at the top, `{name here: module}`, and these statements."""
    bound, whole, statements = {}, {}, []
    for n in tree.body:
        if isinstance(n, ast.FunctionDef):
            continue
        if not isinstance(n, ast.Import) and (not isinstance(n, ast.ImportFrom) or n.level or not n.module) \
                or any(a.name == "*" for a in n.names) or any("." in m for m in ([a.name for a in n.names] if isinstance(n, ast.Import) else [n.module])):
            if module and not isinstance(n, (ast.Import, ast.ImportFrom)):
                raise Refused("module-does-more", f"{module}:{n.lineno}: a statement that is not a function")
            raise Refused("binding-not-read", f"line {n.lineno}: only functions, and `from m import f` or `import m` before them")
        if len(statements) != tree.body.index(n):
            raise Refused("binding-not-read", f"line {n.lineno}: an import after a function")
        statements.append(n)
        for a in n.names:
            plain([a.name, a.asname or a.name], f"line {n.lineno}")
            if (here := a.asname or a.name) in bound or here in whole:
                raise Refused("name-bound-twice", here)
            if isinstance(n, ast.Import):
                whole[here] = a.name
            else:
                bound[here] = (n.module, a.name)
    return bound, whole, statements


def with_names(text, tree, bound, whole):
    """The text with `m_f(x)` where it has `m.f(x)`, `m` a module of `whole`, and `{"m.f": "m_f"}`: each name has the length of what it
    replaces, so that all stands where it stood. A module is used in no other way, and none of these names is one of the file or of its imports."""
    found, lines = {}, [line.encode() for line in text.split("\n")]
    called = {id(n.func.value): n.func for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
              and isinstance(n.func.value, ast.Name) and n.func.value.id in whole}
    for n in ast.walk(tree):
        seen = {n.id} if isinstance(n, ast.Name) else bound_in(n)
        if id(n) not in called and (used := sorted(seen & set(whole))):
            raise Refused("binding-not-read", f"line {getattr(n, 'lineno', 0)}: `{used[0]}` is a module, and only `{used[0]}.f(x)` is read")
    for f in called.values():
        found[f"{f.value.id}.{f.attr}"] = f"{f.value.id}_{f.attr}"
        line = lines[f.lineno - 1]
        if f.lineno != f.end_lineno or line[f.col_offset:f.end_col_offset] != f"{f.value.id}.{f.attr}".encode():
            raise Refused("binding-not-read", f"line {f.lineno}: `{f.value.id}.{f.attr}` is not written in one piece")
        lines[f.lineno - 1] = line[:f.col_offset] + found[f"{f.value.id}.{f.attr}"].encode() + line[f.end_col_offset:]
    plain(found.values(), "a function of a module")
    if len(set(found.values())) != len(found):
        raise Refused("name-bound-twice", ", ".join(sorted(found)))
    if both := sorted(set(found.values()) & set().union(bound, whole, *({n.id} if isinstance(n, ast.Name) else bound_in(n) for n in ast.walk(tree)))):
        raise Refused("name-bound-twice", ", ".join(both))

    class Named(ast.NodeTransformer):
        def visit_Attribute(self, n):
            if isinstance(n.value, ast.Name) and n.value.id in whole:
                return ast.Name(found[f"{n.value.id}.{n.attr}"], n.ctx)
            return self.generic_visit(n)

    text = b"\n".join(lines).decode()
    _, made = parsed(text.encode(), "what was put together")
    if ast.dump(Named().visit(tree)) != ast.dump(made):
        raise Refused("invalid-source", "the names of the modules")
    return text, made, found


def without(text, statements):
    """The text with these statements blanked, so that what is left stands where it stood."""
    lines, met = [line.encode() for line in text.split("\n")], set()
    for n in statements:
        for i in range(n.lineno - 1, n.end_lineno):
            start = n.col_offset if i == n.lineno - 1 else 0
            end = n.end_col_offset if i == n.end_lineno - 1 else len(lines[i])
            lines[i] = lines[i][:start] + b" " * (end - start) + lines[i][end:]
            met.add(i)
    for i in met:
        # `import a; import b`: nothing but imports is on these lines.
        code, mark, words = lines[i].partition(b"#")
        lines[i] = (code.replace(b";", b" ") + mark + words).rstrip()
    made = b"\n".join(lines)
    try:
        said = tokenize.detect_encoding(io.BytesIO(made).readline)[0]
    except SyntaxError:
        said = None
    if said != "utf-8":
        raise Refused("invalid-source", "`coding` in a comment, which would say how the file is written once the import before it is gone")
    return made.decode()


def renamed(fn, new):
    fn = copy.deepcopy(fn)
    fn.name = new.get(fn.name, fn.name)
    for n in ast.walk(fn):
        if isinstance(n, ast.Name):
            n.id = new.get(n.id, n.id)
    return ast.dump(fn)


def segment(text, fn, new):
    """The text of a function, with the names of `new` written otherwise."""
    lines = [line.encode() for line in text.split("\n")][fn.lineno - 1:fn.end_lineno]
    lines[-1] = lines[-1][:fn.end_col_offset]
    places = [(n.lineno - fn.lineno, n.col_offset, n.id) for n in ast.walk(fn) if isinstance(n, ast.Name) and n.id in new]
    if fn.name in new:
        places.append((0, len(lines[0]) - len(re.sub(rb"^[ \t\f]*def\s+", b"", lines[0])), fn.name))
    for line, at, name in sorted(places, reverse=True):
        # Python reads some letters as others, and a name may stand on the line after `def`.
        if lines[line][at:at + len(name.encode())] != name.encode():
            raise Refused("invalid-source", f"line {fn.lineno + line}: `{name}` is not written as it is read")
        lines[line] = lines[line][:at] + new[name].encode() + lines[line][at + len(name.encode()):]
    return b"\n".join(lines).decode()


#: Calls whose result is no list that was given.
FRESH = ("list", "sorted", "len", "range", "sum", "abs", "int", "bool")


def effects(functions, name, known=None):
    """What the text of a function may do to the lists that it is given, by the number of the argument. An item of an argument that is itself a list is
    not looked at. `known`: what was found of the functions that it calls."""
    known = {} if known is None else known
    if name in known:
        return known[name]
    # A function that calls itself is refused elsewhere.
    known[name] = {"writes": set(), "appends": set(), "cuts": set()}
    fn = functions[name]
    params = {a.arg: {i} for i, a in enumerate(fn.args.args)}

    def lists(e):
        """The arguments of which this value may be the very list."""
        match e:
            case ast.Name(n):
                return params.get(n, set())
            case ast.IfExp(_, a, b):
                return lists(a) | lists(b)
            case ast.BoolOp(_, parts) | ast.Tuple(parts) | ast.List(parts):
                return set().union(*map(lists, parts))
            case ast.NamedExpr(_, value) | ast.Starred(value):
                return lists(value)
            case ast.Subscript(value, i) if not isinstance(value, ast.Name) and not isinstance(i, ast.Slice):
                return lists(value)
            case ast.Call(f, args, words):
                # What a call gives back may be each of its arguments.
                if isinstance(f, ast.Name) and f.id in FRESH and f.id not in functions:
                    return set()
                return set().union(*map(lists, args), *(lists(w.value) for w in words))
        return set()

    def bind(target, value):
        new = {n.id for n in ast.walk(target) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store) and not value <= params.get(n.id, set())}
        params.update({n: params.get(n, set()) | value for n in new})
        return bool(new)

    # A name may have been each list that it was given.
    again = True
    while again:
        again = False
        for n in ast.walk(fn):
            match n:
                case ast.Assign(targets, value):
                    again |= any([bind(t, lists(value)) for t in targets])
                case ast.AnnAssign(target, value=ast.expr() as value) | ast.NamedExpr(target, value):
                    again |= bind(target, lists(value))
                case ast.For(target, value) if not isinstance(value, ast.Name):
                    again |= bind(target, lists(value))
    done = {"writes": set(), "appends": set(), "cuts": set()}
    others = {k: v for k, v in functions.items() if k != name}
    for n in ast.walk(fn):
        match n:
            case ast.Subscript(value, ctx=ast.Store() | ast.Del()):
                done["writes"] |= lists(value)
            case ast.Call(ast.Attribute(value, does)) if does in EFFECTS:
                done[EFFECTS[does]] |= lists(value)
            case ast.Call(ast.Name(f), args, words) if f in others:
                inner, order = effects(functions, f, known), [a.arg for a in others[f].args.args]
                for i, a in [*enumerate(args), *((order.index(w.arg), w.value) for w in words if w.arg in order)]:
                    for k in done:
                        done[k] |= lists(a) if i in inner[k] else set()
    known[name] = done
    return done


def checked(summaries, source, bound, given, used, dotted):
    """The summaries of the functions that are taken, `{name here: summary}`; each is about these very texts. `dotted`: the names `m.f`."""
    if summaries is None:
        return {}
    if not isinstance(summaries, dict) or set(summaries) != {"schema", "summaries"} or summaries["schema"] != SCHEMA \
            or not isinstance(summaries["summaries"], list):
        raise Refused("summary-refused", "the list of summaries has another schema")
    found = {}
    for s in summaries["summaries"]:
        if not isinstance(s, dict) or set(s) != FIELDS:
            wrong = sorted(map(str, set(s) ^ FIELDS)) if isinstance(s, dict) else ["no object"]
            raise Refused("summary-refused", f"fields: {', '.join(wrong)}")
        what = f"{s['module']}.{s['function']}"
        # A function that is supposed has no text and no certificate: that comes before the form.
        if s["status"] != "verified" or s["assumed"] != []:
            raise Refused("summary-supposed", f"{what}: {s['status']}, assumed {s['assumed']}")
        user = s["consumer"]
        if not isinstance(user, dict) or set(user) != {"source", "name"}:
            raise Refused("summary-refused", f"{what}: consumer")
        if user["source"] != source:
            raise Refused("summary-stale", f"{what}: made for another text of the file that calls it")
        here = user["name"]
        if here in dotted.values():
            raise Refused("summary-refused", f"{what}: `{here}` is no name of the file that calls it")
        here = dotted.get(here, here) if isinstance(here, str) else None
        if here is None or bound.get(here) != (s["module"], s["function"]) or here in found:
            raise Refused("summary-refused", f"{what}: `{here}` is not bound to it, or has two summaries")
        text, functions, sha = given[s["module"]]
        if s["source"] != sha:
            raise Refused("summary-stale", f"{what}: made for another text of `{s['module']}`")
        fn = functions[s["function"]]
        if s["code"] != digest(ast.get_source_segment(text, fn).encode("utf-8")):
            raise Refused("summary-stale", f"{what}: made for another text of the function")
        entry, certificate = s["entry"], s["certificate"]
        if entry not in ({"from": "declared"}, {"from": "uses"}) and not (
                isinstance(entry, dict) and set(entry) == {"from", "calls", "supposed"} and entry["from"] == "callers"
                and entry["supposed"] == "no other caller" and isinstance(entry["calls"], list) and entry["calls"]
                and all(isinstance(c, dict) and set(c) == {"in"} and isinstance(c["in"], str) for c in entry["calls"])):
            raise Refused("summary-refused", f"{what}: entry")
        if not certificate or not isinstance(certificate, dict):
            raise Refused("summary-refused", f"{what}: verified, and no certificate is named")
        size = len(fn.args.args)
        if s["returns"] not in ("always", "perhaps") or not isinstance(s["arguments"], list) or len(s["arguments"]) != size \
                or any(not isinstance(a, str) or a not in ARGUMENTS for a in s["arguments"]) or s["result"] not in tuple(RESULT_KINDS.values()):
            raise Refused("summary-refused", f"{what}: a type that is none of this rule, or the number of arguments")
        for k in ("writes", "appends", "cuts"):
            if not isinstance(s[k], list) or any(type(i) is not int or not 0 <= i < size for i in s[k]) or s[k] != sorted(set(s[k])):
                raise Refused("summary-refused", f"{what}: {k}")
        found[here] = s
    return {n: s for n, s in found.items() if n in used}


def circle(source, modules, module):
    """The files that import each other, from the first one back to it, or `None`."""
    def taken(text):
        try:
            tree = ast.parse(text)
        except (SyntaxError, ValueError, RecursionError, MemoryError):
            return []
        return [m for n in ast.walk(tree) for m in ([n.module] if isinstance(n, ast.ImportFrom) else
                                                     [a.name for a in n.names] if isinstance(n, ast.Import) else [])]
    files = {**modules, module: source}
    ways = [[module, m] for m in taken(source)]
    seen = set()
    while ways:
        way = ways.pop()
        if way[-1] in way[:-1]:
            return way[way.index(way[-1]):]
        if way[-1] in files and way[-1] not in seen:
            seen.add(way[-1])
            ways += [way + [m] for m in taken(files[way[-1]])]
    return None


class File:
    """One of the files: its text, where a call `m.f` has a name of its own; its functions; and `refs`, which function each of its names is."""
    def __init__(self, source, module, first=False):
        self.name, self.sha = module, digest(source)
        # Each node stands in `written` where it stands in `text`.
        text, tree = parsed(source, module or "the file")
        bound, files, self.statements = imports_of(tree, None if first else module)
        self.written, self.words = text, written_in(tree)
        self.text, tree, self.dotted = with_names(text, tree, bound, files)
        self.taken = list(dict.fromkeys([m for m, _ in bound.values()] + list(files.values())))
        bound.update({here: (files[n.split(".")[0]], n.split(".")[1]) for n, here in self.dotted.items()})
        self.functions = functions_only(ast.Module([n for n in tree.body if isinstance(n, ast.FunctionDef)], []), module or "the file")
        if both := sorted(set(self.functions) & (set(bound) | set(files))):
            raise Refused("name-bound-twice", ", ".join(both))
        self.bound, self.refs = bound, {**{n: (module, n) for n in self.functions}, **bound}


def loaded(first, source, modules):
    """The files that the import of `first` loads, in the order in which they are met."""
    given, left = {}, [first]
    while left:
        f = left.pop(0)
        if missing := sorted(set(f.taken) - set(modules)):
            raise Refused("module-missing", ", ".join(missing))
        for m in sorted(f.taken):
            if m in sys.stdlib_module_names or m.startswith("__") or f is first and m == first.name:
                raise Refused("binding-not-read", f"{m}: a module of Python, or this one")
        if way := circle(source, modules, first.name):
            raise Refused("recursion", "files that import each other: " + " -> ".join(way))
        for m in f.taken:
            if m not in given:
                try:
                    given[m] = File(modules[m], m)
                except Refused as why:
                    raise why if m in why.detail else Refused(why.reason, f"{m}: {why.detail}") from None
                left.append(given[m])
    for f in (first, *given.values()):
        for m, there in f.bound.values():
            if there not in given[m].functions:
                raise Refused("binding-not-read", f"{m} has no function {there}")
    return given


def compose(source, modules, summaries, module):
    """The text of one file, the facts that the summaries give to its calls, and what was put together."""
    first = File(source, module, True)
    own, given = first.functions, loaded(first, source, modules)
    # A name that is made here stands in none of the files, and means one function.
    mine = {}
    for f in (first, *given.values()):
        for n in f.dotted.values():
            if mine.setdefault(n, f.refs[n]) != f.refs[n] or any(n in g.words for g in (first, *given.values())):
                raise Refused("name-bound-twice", f"{n}: made for {'.'.join(mine[n])}, and a name of these files already")
    used = {n: b for n, b in first.bound.items() if any(n in names(fn) for fn in own.values())}
    if len(set(used.values())) != len(used):
        raise Refused("name-bound-twice", "one function under two names")
    said = checked(summaries, digest(source), first.bound, {m: (f.written, f.functions, f.sha) for m, f in given.items()}, used, first.dotted)

    # Each function that is taken, and those that it speaks of, in its file or in another: `where` has its name in the text that is made.
    reached, left = {}, list(used.values())
    while left:
        if (one := left.pop()) not in reached:
            m, n = one
            reached[one] = next((here for here, it in used.items() if it == one), n)
            left += sorted(given[m].refs[k] for k in names(given[m].functions[n]) & set(given[m].refs))
    parts, where = [without(first.text, first.statements).rstrip("\n") + "\n"], dict.fromkeys(own, module)
    meant = {n: ast.dump(fn) for n, fn in own.items()}
    # The functions that each function may name, by their names in the text that is made.
    may = {n: names(fn) & set(first.refs) for n, fn in own.items()}
    for m, f in given.items():
        mine = sorted((n for w, n in reached if w == m), key=lambda n: f.functions[n].lineno)
        new = {k: reached[it] for k, it in f.refs.items() if it in reached and reached[it] != k}
        for n in mine:
            fn, here = f.functions[n], reached[m, n]
            if here in where:
                raise Refused("name-bound-twice", f"{here}: in {m} and in {where[here] or 'the file'}")
            where[here] = m
            if any(k is not fn and bound_in(k) & set(new) or isinstance(k, ast.Name) and k.id in new and not isinstance(k.ctx, ast.Load)
                   for k in ast.walk(fn)):
                raise Refused("name-bound-twice", f"{m}.{n}: a local has the name of a function that is taken")
            # A name that is written there now has to be new in each text: `len`, `range`, a local.
            if both := sorted({new[k] for k in {n, *names(fn)} & set(new)} & set().union(*(names(f.functions[k]) for k in mine))):
                raise Refused("name-bound-twice", f"{both[0]}: in {m} already")
            meant[here] = renamed(fn, new)
            may[here] = {reached[f.refs[k]] for k in names(fn) & set(f.refs)}
            parts.append("\n\n" + segment(f.text, fn, new) + "\n")
    whole = "".join(parts)
    _, made = parsed(whole.encode(), "what was put together")
    if [(f.name, ast.dump(f)) for f in made.body if isinstance(f, ast.FunctionDef)] != list(meant.items()) or len(made.body) != len(meant):
        raise Refused("invalid-source", "what was put together is not made of these functions")
    functions = {f.name: f for f in made.body}
    for name, fn in functions.items():
        for n in sorted(names(fn) & set(functions) - may[name]):
            raise Refused("name-bound-twice", f"`{n}` in `{name}` is not the one of {where[n] or 'the file'}")
    known = {}
    for here, s in said.items():
        for k, places in effects(functions, here, known).items():
            if lost := sorted(places - set(s[k])):
                raise Refused("summary-disagrees", f"{s['module']}.{s['function']}: the text {k} argument {lost[0]}, and the summary does not say it")

    facts, lost = [], []
    for name, fn in functions.items():
        for node in ast.walk(fn):
            if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in used and where[name] == module):
                continue
            called, m = node.func.id, ".".join(used[node.func.id])
            params = functions[called].args.args
            at = f"{module or name}@{node.lineno}:{node.col_offset}"
            if called not in said:
                if bare := [a.arg for a in params if a.annotation is None]:
                    lost.append((node.lineno, node.col_offset, f"{at}: {m}: no summary, and no type for " + ", ".join(bare)))
                continue
            for i, conclusion in enumerate(said[called]["arguments"][:len(node.args)]):
                word = params[i].annotation
                if word and calls.CONCLUSIONS.get(TYPES.get(ast.unparse(word))) != conclusion:
                    raise Refused("summary-disagrees", f"{at}: {m}: `{params[i].arg}` is declared otherwise than {conclusion}")
                facts.append(dict(obligation=f"{name}@{node.lineno}:{node.col_offset}/{i}", conclusion=conclusion, source=digest(whole.encode()),
                                  status="verified", certificate=said[called]["certificate"]))
    if lost:
        raise Refused("summary-missing", "; ".join(d for *_, d in sorted(lost)))
    supposed = [f"the text of `{m}` is the one that Python imports, and nothing else writes in it" for m in given]
    supposed += [f"{s['module']}.{s['function']}: no other caller" for s in said.values() if s["entry"]["from"] == "callers"]
    about = dict(modules={m: dict(source=f.sha, functions=[n for n, w in where.items() if w == m]) for m, f in given.items()},
                 supposed=supposed, summaries=[dict(module=s["module"], function=s["function"], name=s["consumer"]["name"], certificate=s["certificate"])
                                               for n, s in said.items()])
    return whole, facts, about, said


def candidate(session, source, modules, summaries=None, module=None, requested="auto", facts=None, types="rules", entry=None):
    """As `strict.candidate`, for a file that imports. `modules`: the bytes of each file, by its name; `module`: the name of
    this one, for the messages. `composed` in the answer has the text that was read: its lines are those of the file, and
    the functions of the others come after."""
    from .strict import candidate as one_file
    refused = dict(schema=1, source=digest(source), requested=requested, mode=None, rule=None, facts=[], span=None, status="refused")
    try:
        whole, more, about, said = compose(source, dict(modules or {}), summaries, module)
    except Refused as why:
        return dict(refused, reason=why.reason, detail=why.detail), None
    except (RecursionError, MemoryError):
        return dict(refused, reason="invalid-source", detail="too deep"), None
    if facts is not None and isinstance(facts, dict) and isinstance(facts.get("facts"), list):
        # What is said of this file is said of the one that is read: its calls stand at the same places.
        facts = dict(facts, facts=[dict(f, source=digest(whole.encode())) if isinstance(f, dict) and f.get("source") == digest(source)
                                   else f for f in facts["facts"]] + more)
    elif facts is None and more:
        facts = dict(schema=calls.FACTS_SCHEMA, facts=more)
    info, result = one_file(session, whole.encode(), requested, facts, types, entry)
    results = info.pop("results", {})
    info.update(about, source=digest(source), composed=dict(source=digest(whole.encode()), text=whole))
    for n, s in said.items():
        if result is not None and results.get(n) != s["result"]:
            info.update(status="refused", reason="summary-disagrees",
                        detail=f"{s['module']}.{s['function']}: gives {results.get(n)}, and the summary says {s['result']}")
            return info, None
    return info, result
