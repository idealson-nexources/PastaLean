"""Write the types of a `.pyi` in a source, as texts, on the lines that are there: `docs/annotate.md`.

    python -m pastalean.annotate SOURCE.py INTERFACE.pyi --to ANOTHER.py --check 'COMMAND {folder} {source}'
    python -m pastalean.annotate SOURCE.py INTERFACE.pyi --to ANOTHER.py --by-hand

Only for modules that hold `def` and nothing else. Whatever is not read is refused with a word, and then nothing is written."""
import argparse
import ast
import builtins
import hashlib
import io
import json
import re
import shlex
import subprocess
import symtable
import sys
import tokenize
import warnings
from pathlib import Path

#: The line of an interface that names its source.
MADE_FOR = re.compile(rb"^# source: ([0-9a-f]{64})\r?$", re.M)
NAMES = {"int", "bool", "str", "object", "list"}

# What each refusal says, and whether an interface beside the source is still justified. "others": not for this function.
WORDS = {
    "invalid-source": ("it is not a text of Python 3.12", "no"),
    "warning": ("Python warns when it compiles the text, and shows the line", "yes"),
    "encoding": ("it is not UTF-8, or it begins with a byte order mark", "yes"),
    "line-ends": ("a line ends with `\\r` alone", "yes"),
    "future-import": ("`from __future__` changes the code of each function", "yes"),
    "import-with-effect": ("what is imported does more, at its top, than define", "yes"),
    "import": ("nobody has said what the import runs", "yes"),
    "class": ("a class: there an annotation may make a field", "yes"),
    "statement": ("the module does more than define functions", "yes"),
    "async": ("a coroutine", "yes"),
    "type-parameters": ("a function with type parameters", "yes"),
    "defined-twice": ("the name is given twice", "yes"),
    "special-name": ("Python gives this name of a module a meaning", "yes"),
    "decorator-reads-annotations": ("the decorator reads the annotations: they would change what the name holds", "others"),
    "decorator": ("nobody knows what the decorator reads", "others"),
    "default": ("a default that is not a constant runs with the `def`", "yes"),
    "body-on-header": ("the body begins on the line of the header: its columns would move", "yes"),
    "header-on-lines": ("the header has several lines: a tracer would see the lines of the annotations", "yes"),
    "annotation-evaluated": ("an annotation is there already, and `def` evaluates it", "yes"),
    "annotation-disagrees": ("an annotation is there already, and the interface has another one", "no"),
    "parameters": ("a parameter with `*`, or one that goes by name only", "yes"),
    "body-reads-annotations": ("a body reads what the annotations change", "yes"),
    "body": ("a body has a form or a name whose effect on the annotations is not known", "yes"),
    "invalid-interface": ("the interface is not a text of Python 3.12", "no"),
    "interface-stale": ("the interface was made for another text, or was changed since, or has no record that says for which", "no"),
    "interface-unchecked": ("nobody has made the interface again to compare it, and nobody says that it was written by hand", "no"),
    "interface-disagrees": ("the interface has a function, or parameters, that the source has not", "no"),
    "interface-not-read": ("the interface has more than imports and functions with all their types", "yes"),
    "import-needed": ("the type needs an import, which would run in the source and not in the interface", "yes"),
    "name-rebound": ("the module gives another meaning to a name of the type", "yes"),
    "name-unresolved": ("nothing defines a name of the type", "no"),
    "type-not-read": ("the type has a form that is not written", "yes"),
}
# A name by which a decorator gets the annotations of what it decorates.
READERS = {"__annotations__", "__annotate__", "annotations", "get_annotations", "get_type_hints", "signature", "getfullargspec", "wraps",
           "update_wrapper", "WRAPPER_ASSIGNMENTS", "format", "format_map", "singledispatch", "singledispatchmethod", "register", "staticmethod",
           "classmethod", "getsource", "getsourcelines", "vars", "globals", "eval", "exec", "getattr", "__dict__", "__code__", "__globals__"}
# The names that a body may use besides its own and the functions of the module.
KNOWN = {"abs", "all", "any", "bin", "bool", "chr", "dict", "divmod", "enumerate", "filter", "int", "isinstance", "len", "list", "map", "max", "min", "ord",
         "pow", "print", "range", "repr", "reversed", "round", "set", "sorted", "str", "sum", "tuple", "zip", "float", "object",
         "AssertionError", "Exception", "IndexError", "KeyError", "OverflowError", "TypeError", "ValueError", "ZeroDivisionError"}
# The methods that a body may call, those of `list`, `dict`, `set`, `str` and `int`: none reads an attribute that a text names, as `format` does.
METHODS = {"add", "append", "bit_count", "bit_length", "capitalize", "casefold", "center", "clear", "copy", "count", "difference", "difference_update", "discard",
           "endswith", "extend", "find", "get", "index", "insert", "intersection", "intersection_update", "isalnum", "isalpha", "isdecimal", "isdigit",
           "isdisjoint", "islower", "isnumeric", "isspace", "issubset", "issuperset", "isupper", "items", "join", "keys", "ljust", "lower", "lstrip",
           "partition", "pop", "popitem", "remove", "removeprefix", "removesuffix", "replace", "reverse", "rfind", "rindex", "rjust", "rpartition", "rsplit",
           "rstrip", "setdefault", "sort", "split", "splitlines", "startswith", "strip", "swapcase", "symmetric_difference", "symmetric_difference_update",
           "title", "union", "update", "upper", "values", "zfill"}
# The beginnings of the attributes that lead from a frame, a generator or a traceback to the names of the module.
INSIDE = ("f_", "gi_", "tb_", "cr_", "ag_", "co_", "format")
# The statements and the expressions that a body may have.
FORMS = (ast.Expr, ast.Assign, ast.AugAssign, ast.AnnAssign, ast.Return, ast.If, ast.For, ast.While, ast.Break, ast.Continue, ast.Pass, ast.Raise, ast.Assert, ast.Delete,
         ast.Try, ast.ExceptHandler, ast.BoolOp, ast.NamedExpr, ast.BinOp, ast.UnaryOp, ast.IfExp, ast.Dict, ast.Set, ast.ListComp, ast.SetComp, ast.DictComp,
         ast.GeneratorExp, ast.comprehension, ast.Compare, ast.Call, ast.keyword, ast.FormattedValue, ast.JoinedStr, ast.Constant, ast.Attribute, ast.Subscript,
         ast.Starred, ast.Name, ast.List, ast.Tuple, ast.Slice, ast.expr_context, ast.boolop, ast.operator, ast.unaryop, ast.cmpop)


class NotRead(Exception):
    """A type that is not written: the word, and what is said of it."""

    def __init__(self, word, detail):
        super().__init__(detail)
        self.word, self.detail = word, detail


def written(node):
    """The text of a type. Made from the tree and never from the text that was given: no quote, `\\` or new line can come out."""
    match node:
        case ast.Name(id=name) if name in NAMES:
            return name
        case ast.Constant(value=None):
            return "None"
        case ast.BinOp(left=a, op=ast.BitOr(), right=b) if not isinstance(b, ast.BinOp):
            return f"{written(a)} | {written(b)}"
        case ast.Subscript(value=ast.Name(id="list"), slice=item):
            return f"list[{written(item)}]"
    raise NotRead("type-not-read", ast.unparse(node))


def read_type(text):
    """The tree of a type that stands in a text, or `None`: only what `written` writes, letter for letter."""
    try:
        node = ast.parse(text, mode="eval").body
        return node if written(node) == text else None
    except (SyntaxError, ValueError, NotRead, RecursionError):
        return None


def spelled(text):
    """The type in a text as `written` writes it, or the text itself."""
    try:
        return written(ast.parse(text, mode="eval").body)
    except (SyntaxError, ValueError, NotRead, RecursionError):
        return text


def with_texts_read(tree):
    """The texts that are types become types, in the headers of the functions; are there any? The tree is changed."""
    found = False
    for fn in ast.walk(tree):
        if not isinstance(fn, ast.FunctionDef):
            continue
        for holder, field in [(fn, "returns")] + [(a, "annotation") for a in (*fn.args.posonlyargs, *fn.args.args)]:
            note = getattr(holder, field)
            if isinstance(note, ast.Constant) and isinstance(note.value, str) and (made := read_type(note.value)) is not None:
                for n in ast.walk(made):
                    ast.copy_location(n, note)
                setattr(holder, field, made)
                found = True
    return found


def constant(node):
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        node = node.operand
        return isinstance(node, ast.Constant) and type(node.value) in (int, float)
    return isinstance(node, ast.Constant)


def text_of(node):
    return node.value if isinstance(node, ast.Constant) and isinstance(node.value, str) else None


def docstring(node, first):
    return first and isinstance(node, ast.Expr) and text_of(node.value) is not None


def parameters(fn):
    a = fn.args
    return [*a.posonlyargs, *a.args], [x for x in (a.vararg, *a.kwonlyargs, a.kwarg) if x]


def defaults(fn):
    return [d for d in (*fn.args.defaults, *fn.args.kw_defaults) if d is not None]


def words_in(node):
    """The names, the attributes and the short texts of a tree, with their places."""
    for n in ast.walk(node):
        name = n.id if isinstance(n, ast.Name) else n.attr if isinstance(n, ast.Attribute) else n.name if isinstance(n, ast.alias) else text_of(n)
        if name is not None:
            yield name, getattr(n, "lineno", 0)


def effect(name, modules, seen=()):
    """The first place where the module `name` does more than define, or import what does no more; `None` if there is none, or no text."""
    if name in seen or name not in modules:
        return None
    try:
        tree = ast.parse(modules[name], feature_version=(3, 12))
    except (SyntaxError, ValueError):
        return f"{name}:1"
    for i, n in enumerate(tree.body):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            for other in imported(n):
                if place := effect(other, modules, (*seen, name)):
                    return place
        elif not (docstring(n, i == 0) or isinstance(n, ast.Pass) or isinstance(n, ast.FunctionDef) and not n.decorator_list and all(map(constant, defaults(n)))
                  and not any(isinstance(a.annotation, ast.expr) and text_of(a.annotation) is None for a in sum(parameters(n), []))
                  and (n.returns is None or text_of(n.returns) is not None)
                  or isinstance(n, ast.Assign) and constant(n.value) and all(isinstance(t, ast.Name) for t in n.targets)):
            return f"{name}:{n.lineno}"
    return None


def imported(node):
    if isinstance(node, ast.Import):
        return [a.name for a in node.names]
    return [node.module or "", *(f"{node.module or ''}.{a.name}".lstrip(".") for a in node.names)]


def read_by(decorator, tree, modules):
    """The place where the decorator reads the annotations, if a text that is given shows it."""
    texts = [("", tree)]
    for n in ast.walk(tree):
        for name in imported(n) if isinstance(n, (ast.Import, ast.ImportFrom)) else ():
            if name in modules:
                try:
                    texts.append((f"{name}:", ast.parse(modules[name])))
                except (SyntaxError, ValueError):
                    pass
    aliases = {a.asname: a.name for n in ast.walk(tree) if isinstance(n, (ast.Import, ast.ImportFrom)) for a in n.names if a.asname}
    todo, seen = [("", decorator)], set()
    while todo:
        where, node = todo.pop()
        for name, line in words_in(node):
            name = aliases.get(name, name).split(".")[-1]
            if name in READERS:
                return f"{where}{line}"
            if name not in seen:
                seen.add(name)
                todo += [(w, n) for w, t in texts for n in ast.walk(t) if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name == name]
    return None


def names_of_module(table):
    """The names that a function, or what is inside it, looks up in the module: Python's own scopes. The variable of a comprehension is one
    of the comprehension alone, and the same name beside it is the one of the module."""
    return {x.get_name() for x in table.get_symbols() if x.is_global()}.union(*map(names_of_module, table.get_children()))


def of_body(fn, functions, table):
    """What in a body is outside: the word, the node and what is said of it. Only what is on the lists is taken."""
    others = names_of_module(table)
    called, notes = set(), set()
    for n in ast.walk(fn):
        if isinstance(n, ast.Call):
            called.add(id(n.func))
        if isinstance(n, ast.AnnAssign):
            notes |= {id(x) for x in ast.walk(n.annotation)}
            if not isinstance(n.target, ast.Name):
                yield "body", n, "an annotation that runs"
    for n in (n for i, s in enumerate(fn.body) if not docstring(s, i == 0) for n in ast.walk(s)):
        if id(n) in notes:
            continue
        if text_of(n) is not None and "__annotations__" in n.value:
            yield "body-reads-annotations", n, "`__annotations__`"
        if not isinstance(n, FORMS):
            yield "body", n, type(n).__name__
        elif isinstance(n, ast.Attribute) and not (n.attr in METHODS and id(n) in called):
            yield "body-reads-annotations" if n.attr in READERS or n.attr.startswith(("__", *INSIDE)) else "body", n, f"`.{n.attr}`"
        elif isinstance(n, ast.BinOp) and isinstance(n.op, ast.Mod) and (isinstance(n.left, ast.JoinedStr) or text_of(n.left) is not None):
            yield "body", n, "`%` on a text"
        elif isinstance(n, ast.Name) and n.id in others:
            if n.id in functions:
                if id(n) not in called:
                    yield "body", n, f"`{n.id}` in another place than a call"
            elif n.id not in KNOWN:
                yield "body-reads-annotations" if n.id in READERS else "body", n, f"`{n.id}`"


def closing(text, fn):
    """The byte just behind the `)` of the header, and the line of its `:`."""
    depth, end = 0, None
    lines = [line + "\n" for line in text.split("\n")[fn.lineno - 1:]]
    for t in tokenize.generate_tokens(io.StringIO("".join(lines)).readline):
        if t.type == tokenize.OP:
            if t.string in "([{":
                depth += 1
            elif t.string in ")]}":
                depth -= 1
                end = end or (t.end if depth == 0 else None)
            elif t.string == ":" and depth == 0:
                line, column = end
                return (fn.lineno + line - 1, len(lines[line - 1][:column].encode())), fn.lineno + t.start[0] - 1
    raise AssertionError(fn.name)


class Reading:
    """One question: a source, an interface, and the texts of the modules that stand beside the source."""

    def __init__(self, source, interface, modules, record, checked):
        self.source, self.interface, self.modules, self.record, self.checked = source, interface, modules, record, checked
        self.refused, self.written, self.without, self.edits = [], [], [], []

    def refuse(self, word, node=None, function=None, detail=None, where="source"):
        says, pyi = WORDS[word]
        self.refused.append(dict(word=word, says=says, function=function, line=getattr(node, "lineno", None),
                                 column=getattr(node, "col_offset", None), file=where, detail=detail, pyi=pyi))

    def text(self):
        try:
            encoding = tokenize.detect_encoding(io.BytesIO(self.source).readline)[0]
        except SyntaxError:
            encoding = None
        if encoding != "utf-8":
            return self.refuse("encoding")
        if b"\r" in self.source.replace(b"\r\n", b""):
            return self.refuse("line-ends")
        try:
            text = self.source.decode("utf-8")
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                self.tree = ast.parse(text, feature_version=(3, 12))
                compile(self.tree, "source", "exec", dont_inherit=True)
                self.tables = {t.get_name(): t for t in symtable.symtable(text, "source", "exec").get_children()}
        except UnicodeError:
            return self.refuse("encoding")
        except (SyntaxError, ValueError, RecursionError) as why:
            return self.refuse("invalid-source", detail=str(why))
        if why := warned(self.source):
            self.refuse("warning", detail=why)
        return text

    def module(self, text):
        """The functions, by name; what the module has besides is refused."""
        functions = {}
        for i, n in enumerate(self.tree.body):
            if docstring(n, i == 0):
                continue
            if isinstance(n, ast.ImportFrom) and n.module == "__future__":
                self.refuse("future-import", n)
            elif isinstance(n, (ast.Import, ast.ImportFrom)):
                place = next(filter(None, (effect(name, self.modules) for name in imported(n))), None)
                self.refuse("import-with-effect" if place else "import", n, detail=place)
            elif isinstance(n, ast.AsyncFunctionDef):
                self.refuse("async", n, n.name)
            elif isinstance(n, ast.ClassDef):
                self.refuse("class", n, n.name)
            elif not isinstance(n, ast.FunctionDef):
                self.refuse("statement", n)
            elif n.name in functions:
                self.refuse("defined-twice", n, n.name)
            else:
                functions[n.name] = n
        for name, fn in functions.items():
            if name in ("__getattr__", "__dir__", "__annotations__", "__builtins__", "__path__"):
                self.refuse("special-name", fn, name)
            if fn.type_params:
                self.refuse("type-parameters", fn, name)
            for d in fn.decorator_list:
                place = read_by(d, self.tree, self.modules)
                self.refuse("decorator-reads-annotations" if place else "decorator", d, name, place)
            for d in defaults(fn):
                if not constant(d):
                    self.refuse("default", d, name)
            for note in filter(None, (fn.returns, *(a.annotation for a in sum(parameters(fn), [])))):
                if text_of(note) is None:
                    self.refuse("annotation-evaluated", note, name, ast.unparse(note))
            if fn.body[0].lineno == closing(text, fn)[1]:
                self.refuse("body-on-header", fn.body[0], name)
            for word, node, detail in of_body(fn, functions, self.tables[name]):
                self.refuse(word, node, name, detail)
        return functions

    def types(self, functions):
        """The functions of the interface that the source has, by name: their types in order, the result last."""
        try:
            stub = ast.parse(self.interface.decode("utf-8"), feature_version=(3, 12))
        except (UnicodeError, SyntaxError, ValueError, RecursionError) as why:
            return self.refuse("invalid-interface", detail=str(why), where="interface") or {}
        if why := self.stale():
            self.refuse("interface-stale", detail=why, where="interface")
        if self.checked not in ("again", "by hand"):
            self.refuse("interface-unchecked", detail=self.checked, where="interface")
        elif self.checked == "by hand" and (self.record is not None or MADE_FOR.search(self.interface)):
            self.refuse("interface-unchecked", detail="it has a record, or a line that says for which text it was made: a tool made it", where="interface")
        brought, entries, found = set(), {}, {}
        for i, n in enumerate(stub.body):
            if isinstance(n, (ast.Import, ast.ImportFrom)):
                brought |= {(a.asname or a.name).split(".")[0] for a in n.names}
            elif isinstance(n, ast.Assign) and all(isinstance(t, ast.Name) for t in n.targets):
                brought |= {t.id for t in n.targets}
            elif isinstance(n, ast.ClassDef):
                brought.add(n.name)
            elif isinstance(n, ast.FunctionDef):
                entries.setdefault(n.name, []).append(n)
            elif not docstring(n, i == 0):
                self.refuse("interface-not-read", n, where="interface")
        for name, several in entries.items():
            entry = several[0]
            if name not in functions:
                self.refuse("interface-disagrees", entry, name, "the source has no such function", "interface")
                continue
            if len(several) > 1 or entry.decorator_list:
                overload = all(d == "overload" for e in several for d in map(ast.unparse, e.decorator_list))
                self.refuse("import-needed" if overload and "overload" in brought else "interface-not-read", entry, name, f"{len(several)} entries", "interface")
                continue
            (mine, more), (given, other) = parameters(functions[name]), parameters(entry)
            if more or other:
                self.refuse("parameters", functions[name], name)
                continue
            if [a.arg for a in mine] != [a.arg for a in given]:
                self.refuse("interface-disagrees", entry, name, "other parameters", "interface")
                continue
            notes = [*(a.annotation for a in given), entry.returns]
            if None in notes:
                self.refuse("interface-not-read", entry, name, "a type is missing", "interface")
                continue
            texts = [self.type(t, name, brought, functions) for t in notes]
            if None not in texts:
                found[name] = texts
        return found

    def stale(self):
        """Why the interface is not the one that was made for this text, if a line of it or a record says for which it was made."""
        said = [s.decode() for s in MADE_FOR.findall(self.interface)]
        if self.record is None:
            return "it names its source, and no record is given: nothing says that it was not changed" if said else None
        try:
            record = json.loads(self.record)
            source, interface = record["source"], record["interface"]
        except (ValueError, KeyError, TypeError, RecursionError):
            return "the record has no `source` and `interface`"
        if interface != hashlib.sha256(self.interface).hexdigest():
            return "the record is of another interface"
        if {source, *said} - {hashlib.sha256(x).hexdigest() for x in (self.source, bare(self.source, self.tree))}:
            return "another source"

    def type(self, node, name, brought, functions):
        bad = False
        for n in ast.walk(node):
            if isinstance(n, ast.Name):
                word = ("name-rebound" if n.id in functions else None if n.id in NAMES and n.id not in brought else "import-needed" if n.id in brought
                        else "type-not-read" if hasattr(builtins, n.id) else "name-unresolved")
                if word:
                    self.refuse(word, n, name, f"`{n.id}`", "interface")
                    bad = True
        if bad:
            return None
        try:
            return written(node)
        except NotRead as why:
            self.refuse(why.word, node, name, why.detail, "interface")

    def edit(self, text, functions, types):
        for name, fn in functions.items():
            if name not in types:
                self.without.append(name)
                continue
            *args, result = types[name]
            here = []
            for a, t in zip(parameters(fn)[0], args, strict=True):
                here.append((a.annotation, t, (a.end_lineno, a.end_col_offset), f': "{t}"'))
            here.append((fn.returns, result, closing(text, fn)[0], f' -> "{result}"'))
            for note, t, place, said in here:
                if note is None and place[0] != fn.lineno:
                    self.refuse("header-on-lines", fn, name)
                    break
                elif note is None:
                    self.edits.append((*place, said.encode()))
                elif text_of(note) is not None and spelled(text_of(note)) != t:
                    self.refuse("annotation-disagrees", note, name, f"{text_of(note)!r}, and {t!r} in the interface")
            self.written.append(name)

    def answer(self):
        text = self.text()
        if text is not None:
            functions = self.module(text)
            types = self.types(functions)
            self.edit(text, functions, types)
        done = dict(schema=1, source=hashlib.sha256(self.source).hexdigest(), interface=hashlib.sha256(self.interface).hexdigest(), recorded=self.record is not None, checked=self.checked,
                    status="refused" if self.refused else "annotated", refused=self.refused, functions=[], without=[], inserted=[], result=None)
        if self.refused:
            return done, None
        result = put(self.source, self.edits)
        again = ast.parse(result, feature_version=(3, 12))
        if shape(again) != shape(self.tree):
            raise AssertionError("the annotated text has another tree")
        if why := warned(result):
            raise AssertionError(why)
        done.update(functions=self.written, without=self.without, result=hashlib.sha256(result).hexdigest(),
                    inserted=[[line, column, said.decode()] for line, column, said in sorted(self.edits)])
        return done, result


def warned(source):
    """The first warning of the compiler, which would show the line, or `None`. Nothing is run."""
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        try:
            compile(source, "source", "exec", dont_inherit=True)
        except (SyntaxError, Warning) as why:
            return str(why)


def put(source, edits):
    lines = source.splitlines(keepends=True)
    for line, column, said in sorted(edits, reverse=True):
        lines[line - 1] = lines[line - 1][:column] + said + lines[line - 1][column:]
    return b"".join(lines)


def shape(tree):
    """The tree without the annotations of the headers, with the places of everything that is in a body."""
    said = []
    for n in tree.body:
        if not isinstance(n, ast.FunctionDef):
            said.append(ast.dump(n, include_attributes=True))
            continue
        kept = [(a, a.annotation) for a in sum(parameters(n), [])]
        returns, n.returns = n.returns, None
        for a, _ in kept:
            a.annotation = None
        said.append((n.name, n.lineno, ast.dump(n.args), n.returns, [ast.dump(s, include_attributes=True) for s in n.body]))
        n.returns = returns
        for a, note in kept:
            a.annotation = note
    return said


def bare(source, tree):
    """The source without the annotations that this module writes, letter for letter as it writes them."""
    lines = source.splitlines(keepends=True)
    cuts = []
    for fn in (n for n in tree.body if isinstance(n, ast.FunctionDef)):
        for note, before in [(a.annotation, b": ") for a in parameters(fn)[0]] + [(fn.returns, b" -> ")]:
            if note is None or text_of(note) is None or note.lineno != note.end_lineno or read_type(note.value) is None:
                continue
            line, start = lines[note.lineno - 1], note.col_offset - len(before)
            if line[max(start, 0):note.end_col_offset] == before + f'"{note.value}"'.encode():
                cuts.append((note.lineno - 1, start, note.end_col_offset))
    for i, start, end in sorted(cuts, reverse=True):
        lines[i] = lines[i][:start] + lines[i][end:]
    return b"".join(lines)


def annotate(source: bytes, interface: bytes, modules: dict | None = None, record: bytes | None = None,
             checked: str | None = None):
    """The answer, and the annotated source or `None`. `modules`: the texts of the modules that the source may import, by name. `record`: JSON with the
    SHA-256 of the interface, `interface`, and of the text it was made for, `source`; asked for if the interface has a line `# source:`. `checked`: "again", the producer made the
    interface again and it is the same (`checked_by`); "by hand", no tool made it; all else is refused, and is the reason that is shown."""
    return Reading(source, interface, modules or {}, record, checked).answer()


def checked_by(command, source: Path, interface: Path):
    """Runs the command that makes the interface again and compares it, without a shell: "again" if it ends with 0, or why it does not count.
    `{folder}` is the folder of the interface and `{source}` the source: what does not name both does not look at them."""
    try:
        words = shlex.split(command)
    except ValueError as why:
        return f"the command is not read: {why}"
    if not all(any(w in word for word in words) for w in ("{folder}", "{source}")):
        return "the command names no `{folder}` or no `{source}`"
    words = [w.replace("{folder}", str(interface.parent)).replace("{source}", str(source)) for w in words]
    try:
        run = subprocess.run(words, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except OSError as why:
        return f"the command does not run: {why}"
    said = run.stdout.decode("utf-8", "replace").strip().splitlines()
    return f"the command ends with {run.returncode}" + (f": {said[-1][:300]}" if said else "") if run.returncode else "again"


def main(argv=None):
    p = argparse.ArgumentParser(prog="python -m pastalean.annotate", description=__doc__.splitlines()[0])
    p.add_argument("source", type=Path)
    p.add_argument("interface", type=Path)
    p.add_argument("--to", type=Path, required=True, help="the file to make; it must not be there")
    p.add_argument("--record", type=Path, help="the JSON that says for which text the interface was made; by default `NAME.interface.json` beside `NAME.pyi`, if it is there")
    how = p.add_mutually_exclusive_group()
    how.add_argument("--check", metavar="COMMAND", help="makes the interface again and ends with 0 only if it is the same: run first, with `{folder}` and `{source}` filled in")
    how.add_argument("--by-hand", action="store_true", help="no tool made the interface: it is taken as it is")
    a = p.parse_args(argv)
    if a.to.exists() or a.to.is_symlink():
        p.error(f"{a.to} is there already: nothing is written over")
    record = a.record or a.interface.with_suffix(".interface.json")

    def there():
        """The source, the interface and its record, `None` for what is not there; and the modules beside."""
        return [f.read_bytes() if f.exists() else None for f in (a.source, a.interface, record)], \
            {f.stem: f.read_bytes() for f in a.source.parent.glob("*.py") if f != a.source}

    texts, beside = there()
    if None in texts[:2]:
        p.error("no source, or no interface")
    if a.record and texts[2] is None:
        p.error(f"no record {a.record}")
    checked = checked_by(a.check, a.source, a.interface) if a.check is not None else "by hand" if a.by_hand else None
    if there() != (texts, beside):
        checked = "a file changed while it was compared"
    if a.to.exists() or a.to.is_symlink():
        p.error(f"{a.to} is there now: nothing is written over")
    answer, result = annotate(texts[0], texts[1], beside, texts[2], checked)
    if result is not None:
        with a.to.open("xb") as f:
            f.write(result)
    print(json.dumps(answer, indent=1))
    return result is None


if __name__ == "__main__":
    sys.exit(main())
