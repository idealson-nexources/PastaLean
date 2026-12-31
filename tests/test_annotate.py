"""The types of a `.pyi` written in a source (`docs/annotate.md`): what is written, what is refused, and what two programs that
differ by it show. `modules/larder/shelf.py` and `PastaBench/humaneval` were chosen before the tool."""
import ast
import contextlib
import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import types
from pathlib import Path

from pastalean import Session
from pastalean import annotate as tool_
from pastalean.annotate import WORDS, bare, checked_by, read_type

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent / "PastaBench/humaneval"
MODULES = {
    "shelf": (HERE / "modules/larder/shelf.py", b"def draw(jars: list[int], place: int, /) -> int: ...\n"
              b"def tidy(jars: list[int], wanted: int, /) -> None: ...\ndef spare(jars: list[int], /) -> int: ...\n"),
    "eat": (BENCH / "Eat/solution.py", b"def eat(number: int, need: int, remaining: int, /) -> list[int]: ...\n"),
    "choose_num": (BENCH / "ChooseNum/solution.py", b"def choose_num(x: int, y: int, /) -> int: ...\n"),
}
CALLS = {
    "shelf": ["draw([8, 9, 10], 1)", "draw([], 0)", "draw([5], True)", "draw([1 << 70, 2], 0)", "tidy([3, 4, 3], 3)", "tidy([1], 9)", "tidy([True, 1], 1)", "spare([4])",
              "spare([])", "draw([1], None)", "draw('ab', 0)", "draw([1])"],
    "eat": ["eat(5, 6, 10)", "eat(4, 8, 9)", "eat(1 << 80, 2, 1)", "eat(True, 0, 0)", "eat(1, 'a', 2)", "eat(1)"],
    "choose_num": ["choose_num(12, 15)", "choose_num(13, 12)", "choose_num(7, 7)", "choose_num(1, 1 << 90)", "choose_num(2, 'a')"],
}

F = b"def f(xs, n):\n    return xs[n]\n"
G = b"def f(xs: list[int], n: int, /) -> int: ...\n"
ONE = b"def f(n: int, /) -> object: ...\n"
READING = b"def seen(g):\n    return g.__annotations__ and g\n\n\n@seen\n"
# The label, the source, the interface, the word that must be among the reasons, and the modules beside.
REFUSED = [
    # The three controls of the road map, with neighbours.
    ("a decorator reads `__annotations__`", READING + F, G, "decorator-reads-annotations"),
    ("a decorator reads them through a second function", b"def look(g):\n    return g.__annotations__\n\n\ndef seen(g):\n    look(g)\n    return g\n\n\n@seen\n" + F, G, "decorator-reads-annotations"),
    ("a decorator of a file beside reads them", b"from tools import seen as s\n\n\n@s\n" + F, G, "decorator-reads-annotations", {"tools": READING[:-6]}),
    ("a decorator reads the signature", b"import inspect\n\n\n@inspect.signature\n" + F, G, "decorator-reads-annotations"),
    ("`register` finds the class in the annotation", b"import functools\n\n\n@functools.singledispatch\ndef g(x):\n    return x\n\n\n@g.register\n" + F, G, "decorator-reads-annotations"),
    ("`wraps` copies them", b"from functools import wraps as w\n\n\n@w(len)\n" + F, G, "decorator-reads-annotations"),
    ("a decorator that reads nothing here", b"def same(g):\n    return g\n\n\n@same\n" + F, G, "decorator"),
    ("a decorator of nobody", b"from tools import seen\n\n\n@seen\n" + F, G, "decorator"),
    ("a name that nothing defines", F, G.replace(b"list[int]", b"Vector"), "name-unresolved"),
    ("such a name inside a type", F, G.replace(b"list[int]", b"list[Vector]"), "name-unresolved"),
    ("an import that prints", b"import noisy\n\n\n" + F, G, "import-with-effect", {"noisy": b"print('here')\n"}),
    ("an import that prints, further", b"import calm\n\n\n" + F, G, "import-with-effect", {"calm": b"from noisy import x\n", "noisy": b"x = 1\nprint('here')\n"}),
    ("an import whose decorator runs", b"from calm import g\n\n\n" + F, G, "import-with-effect", {"calm": b"@print\ndef g(x):\n    return x\n"}),
    ("an import that only defines", b"import calm\n\n\n" + F, G, "import", {"calm": b"x = 1\n\n\ndef g(x):\n    return x\n"}),
    ("an import of nobody", b"import os\n\n\n" + F, G, "import"),
    ("an import of the future", b"from __future__ import annotations\n\n\n" + F, G, "future-import"),
    # Names.
    ("a function by the name of a type", F + b"\n\ndef int(n):\n    return n\n", G, "name-rebound"),
    ("another function by the name of a type", F + b"\n\ndef list(n):\n    return n\n", G, "name-rebound"),
    ("a type that has a variable of the module", b"list = tuple\n\n\n" + F, G, "statement"),
    ("a body that writes a name of the module", b"def f(xs, n):\n    global list\n    list = n\n    return xs[n]\n", G, "body"),
    ("a class by the name of a type", b"class int:\n    pass\n\n\n" + F, G, "class"),
    ("a name that the interface imports", F, b"from typing import Any\n" + G.replace(b"-> int", b"-> Any"), "import-needed"),
    ("a name of a type that the interface binds", F, b"from store import int\n" + G, "import-needed"),
    ("two entries", F, b"from typing import overload\n@overload\n" + G + b"@overload\n" + G.replace(b"n: int", b"n: bool"), "import-needed"),
    ("a type of Python that is not written", F, G.replace(b"-> int", b"-> float"), "type-not-read"),
    # The grammar of types.
    ("a type in quotes", F, G.replace(b"list[int]", b"'list[int]'"), "type-not-read"),
    ("a type in quotes, with a quote", F, G.replace(b"list[int]", b"'list[\"int\"]'"), "type-not-read"),
    ("a type with `\\`", F, G.replace(b"list[int]", b"'list[\\\\int]'"), "type-not-read"),
    ("a type with a new line", F, G.replace(b"list[int]", b"'list[int]\\n'"), "type-not-read"),
    ("a type with `\\r`", F, G.replace(b"list[int]", b"'int\\rimport os'"), "type-not-read"),
    ("a type that is called", F, G.replace(b"list[int]", b"list[int]()"), "type-not-read"),
    ("a list of two types", F, G.replace(b"list[int]", b"list[int, int]"), "type-not-read"),
    ("something else than a list with an item", F, G.replace(b"list[int]", b"int[int]"), "type-not-read"),
    # The headers and the module.
    ("an annotation that is evaluated", F.replace(b"(xs,", b"(xs: list[int],"), G, "annotation-evaluated"),
    ("a text that is no constant", F.replace(b"(xs,", b"(xs: f'{1}',"), G, "annotation-evaluated"),
    ("another annotation, in a text", F.replace(b"(xs,", b'(xs: "list[bool]",'), G, "annotation-disagrees"),
    ("a default that is called", F.replace(b"n)", b"n=len('ab'))"), G, "default"),
    ("a default that is a new list", F.replace(b"n)", b"n=[])"), G, "default"),
    ("a default that is a name", F.replace(b"n)", b"n=x)"), G, "default"),
    ("the body on the line of the header", b"def f(xs, n): return xs[n]\n", G, "body-on-header"),
    ("the body on the last line of the header", b"def f(xs,\n      n): return xs[n]\n", G, "body-on-header"),
    ("a header on several lines", b"def f(\n    xs,\n    n\n):\n    return xs[n]\n", G, "header-on-lines"),
    ("a `)` on another line", b"def f(xs, n\n      ):\n    return xs[n]\n", G, "header-on-lines"),
    ("defined twice", F + b"\n\n" + F, G, "defined-twice"),
    ("a class", F + b"\n\nclass A:\n    x = 1\n", G, "class"),
    ("a statement", F + b"\n\nprint(f([1], 0))\n", G, "statement"),
    ("a program", F + b"\n\nif __name__ == '__main__':\n    pass\n", G, "statement"),
    ("a coroutine", b"async " + F, G, "async"),
    ("a type parameter", F.replace(b"f(", b"f[T]("), G, "type-parameters"),
    ("a name of the module that Python asks for", F + b"\n\ndef __getattr__(name):\n    return name\n", G, "special-name"),
    ("parameters with `*`", F.replace(b"n)", b"*n)"), G, "parameters"),
    ("a parameter that goes by name only", F.replace(b"(xs, n)", b"(xs, *, n)"), G, "parameters"),
    # The bodies.
    ("a body reads its annotations", F.replace(b"xs[n]", b"f.__annotations__"), G, "body-reads-annotations"),
    ("a body reads the names of the module", F.replace(b"xs[n]", b"globals()"), G, "body-reads-annotations"),
    ("a body reads them by `format`", F.replace(b"xs[n]", b"'{0.__annotations__}'.format(n)"), G, "body-reads-annotations"),
    # Without a name that stands there: by `eval`, which is the one of the module beside a comprehension, by a format, through a generator or a traceback.
    ("a name of a comprehension, and the same outside of it", b"def f(n):\n    [eval for eval in []]\n    return eval('f.__anno' + 'tations__')\n", ONE, "body-reads-annotations"),
    ("`getattr` beside a comprehension", b"def f(n):\n    {getattr for getattr in ()}\n    return getattr(f, '__anno' + 'tations__')\n", ONE, "body-reads-annotations"),
    ("a comprehension in a comprehension", b"def f(n):\n    return [[vars for vars in []] or vars() for x in [n]]\n", ONE, "body-reads-annotations"),
    ("a format that is put together", b"def f(n):\n    g = (0 for x in [0])\n    return ('{0.__anno' + 'tations__}').format(g.gi_frame.f_globals['f'])\n", ONE, "body-reads-annotations"),
    ("a format through a generator", b"def f(n):\n    g = (0 for x in [0])\n    return ('{0.gi_frame.f_glo' + 'bals[f].__anno' + 'tations__}').format(g)\n", ONE, "body-reads-annotations"),
    ("a format through a traceback", b"def f(n):\n    try:\n        return n[0]\n    except TypeError as e:\n        return ('{0.__trace' + 'back__.tb_frame.f_glo' + 'bals[f].__anno' + 'tations__}').format(e)\n", ONE, "body-reads-annotations"),
    ("`format_map`", F.replace(b"xs[n]", b"'{x}'.format_map(xs)"), G, "body-reads-annotations"),
    ("a method that is not called", F.replace(b"xs[n]", b"xs.append"), G, "body"),
    ("a method that is not on the list", F.replace(b"xs[n]", b"xs.go(n)"), G, "body"),
    ("an attribute in an f-string", F.replace(b"xs[n]", b"f'{xs.gi_frame}'"), G, "body-reads-annotations"),
    ("the frame of a generator", F.replace(b"xs[n]", b"(x for x in xs).gi_frame"), G, "body-reads-annotations"),
    ("`%` on a text", F.replace(b"xs[n]", b"'%s' % xs"), G, "body"),
    ("a `with`", F.replace(b"return xs[n]", b"with xs:\n        return n"), G, "body"),
    ("a `lambda`", F.replace(b"xs[n]", b"sorted(xs, key=lambda x: x)"), G, "body"),
    ("a name of nobody after `del`", F.replace(b"return xs[n]", b"del n\n    return open"), G, "body"),
    # What Python says of the text itself.
    ("a default of which Python warns", F.replace(b"n)", b"n='\\d')"), G.replace(b"n: int", b"n: str"), "warning"),
    ("a body of which Python warns", F.replace(b"xs[n]", b"xs is 1"), G, "warning"),
    ("a body gives the function away", F.replace(b"xs[n]", b"[f]"), G, "body"),
    ("a body defines a function", F.replace(b"    return xs[n]", b"    def g(a: n):\n        return a\n    return g"), G, "body"),
    ("a body imports", F.replace(b"    return", b"    import os\n    return"), G, "body"),
    # The texts.
    ("not UTF-8", b"# coding: latin-1\n" + F, G, "encoding"),
    ("bytes that are not UTF-8", b"# \xe9\n" + F, G, "encoding"),
    ("a byte order mark", b"\xef\xbb\xbf" + F, G, "encoding"),
    ("lines that end with `\\r`", F.replace(b"\n", b"\r"), G, "line-ends"),
    ("not Python", b"def f(:\n", G, "invalid-source"),
    ("Python, but not to be compiled", F + b"return 1\n", G, "invalid-source"),
    # The interface.
    ("an interface that is not Python", F, b"def f(\n", "invalid-interface"),
    ("an interface of another text", F, b"# source: " + b"0" * 64 + b"\n" + G, "interface-stale"),
    ("a function that the source has not", F, G + G.replace(b"def f", b"def g"), "interface-disagrees"),
    ("another parameter", F, G.replace(b"n:", b"m:"), "interface-disagrees"),
    ("a parameter less", F, b"def f(xs: list[int], /) -> int: ...\n", "interface-disagrees"),
    ("a type is missing", F, G.replace(b"n: int", b"n"), "interface-not-read"),
    ("a condition in the interface", F, b"if True:\n    " + G, "interface-not-read"),
    ("a decorator in the interface", F, b"@final\n" + G, "interface-not-read"),
]
def annotate(source, stub, modules=None, record=None, checked=None):
    """The interfaces of these tests are written by hand, except those that have a record or name their source."""
    made = record is not None or b"# source:" in stub
    return tool_.annotate(source, stub, modules, record, checked or ("again" if made else "by hand"))


NOT_JUSTIFIED = {"interface-unchecked", "invalid-source", "annotation-disagrees", "invalid-interface", "interface-stale", "interface-disagrees", "name-unresolved"}

# The label, the source, the interface, and the header that must come out.
ADMITTED = [
    ("a parameter by the name of a type", F.replace(b"xs", b"list").replace(b"n", b"int").replace(b"returint", b"return"),
     G.replace(b"xs", b"list").replace(b"n: int", b"int: int"), 'def f(list: "list[int]", int: "int") -> "int":'),
    ("a default that is a constant", F.replace(b"n)", b"n=-1)"), G, 'def f(xs: "list[int]", n: "int"=-1) -> "int":'),
    ("annotations that are there, in texts", F.replace(b"(xs,", b"(xs: 'list[ int ]',"), G, "def f(xs: 'list[ int ]', n: \"int\") -> \"int\":"),
    ("a `:` on another line than the header, and other `:` and `)`", b"def f(xs, n=':)') \\\n  :  # ):\n    return xs[n]\n", G, 'def f(xs: "list[int]", n: "int"=\':)\') -> "int" \\\n  :'),
    ("lines that end with `\\r\\n`", F.replace(b"\n", b"\r\n"), G, 'def f(xs: "list[int]", n: "int") -> "int":\r'),
    ("other characters before", "\"\"\"é\"\"\"\n\n\ndef f(é, n, /):\n    return é[n]\n".encode(), G.replace(b"xs", "é".encode()), 'def f(é: "list[int]", n: "int", /) -> "int":'),
    ("a union", F, G.replace(b"-> int", b"-> int|None"), 'def f(xs: "list[int]", n: "int") -> "int | None":'),
    ("a separator of lines that Python does not count", "def f(xs, n):\n    return xs[n]  # \x0b\x85\u2028\n\n\ndef g(k):\n    return k\n".encode(), G + b"def g(k: int) -> int: ...\n", 'def g(k: "int") -> "int":'),
    ("a body with methods, texts and an exception", F.replace(b"return xs[n]", b"try:\n        eval = [str(x).strip() for x in xs if x % 2]\n        eval.append(f'{n:>3}')\n    except ValueError as e:\n        raise TypeError(str(e)) from e\n    return len(', '.join(eval))"), G, 'def f(xs: "list[int]", n: "int") -> "int":'),
    ("a form feed", F + b"\x0c\ndef g(k):\n    return k\n", G + b"def g(k: int) -> int: ...\n", 'def g(k: "int") -> "int":'),
    ("a body with what it may have", b"def g(n):\n    return n\n\n\n" + F.replace(b"return xs[n]", b"a: Nobody = [g(x) for x in xs]\n    return a[n]"), G, 'def f(xs: "list[int]", n: "int") -> "int":'),
]


def module(text, name="m"):
    made = types.ModuleType(name)
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        exec(compile(text, f"{name}.py", "exec", dont_inherit=True), made.__dict__)
    return made, out.getvalue()


def ends(made, call):
    """How a call ends: the value or the exception with the lines and columns of its frames, and its lists."""
    name, args = call.split("(", 1)
    args = list(eval(f"({args[:-1]},)"))
    try:
        said = ("value", repr(getattr(made, name)(*args)))
    except Exception as e:
        frames, tb = [], e.__traceback__.tb_next
        while tb:
            frames.append((tb.tb_frame.f_code.co_name, tb.tb_lineno, list(tb.tb_frame.f_code.co_positions())[tb.tb_lasti // 2]))
            tb = tb.tb_next
        said = (type(e).__name__, str(e), frames)
    return said, args


def events(text):
    """What a tracer sees of the import, without the file."""
    seen = []

    def tracer(frame, event, arg):
        seen.append((event, frame.f_lineno, frame.f_code.co_name))
        return tracer
    code = compile(text, "m.py", "exec", dont_inherit=True)
    sys.settrace(tracer)
    try:
        exec(code, {"__name__": "m"})
    finally:
        sys.settrace(None)
    return seen


def without_annotations(text):
    """The tree of a text without the annotations of the headers, and with the places of the bodies. Written apart from the tool."""
    tree = ast.parse(text)
    for n in tree.body:
        if isinstance(n, ast.FunctionDef):
            n.returns = None
            for a in ast.walk(n.args):
                if isinstance(a, ast.arg):
                    a.annotation = None
    return ast.dump(tree), [ast.dump(s, include_attributes=True) for n in tree.body if isinstance(n, ast.FunctionDef) for s in n.body]


def same_program(source, result):
    """What is the same in the two texts: trees, code of each function, names, events of the import."""
    import marshal
    (a, said), (b, told) = module(source), module(result)
    names = [k for k in vars(a) if not k.startswith("__")]
    assert names == [k for k in vars(b) if not k.startswith("__")] and said == told
    assert without_annotations(source) == without_annotations(result)
    assert events(source) == events(result)
    for k in names:
        f, g = getattr(a, k), getattr(b, k)
        assert marshal.dumps(f.__code__) == marshal.dumps(g.__code__) and f.__defaults__ == g.__defaults__ and f.__doc__ == g.__doc__
    return a, b


def test_modules():
    for name, (path, stub) in MODULES.items():
        source = path.read_bytes()
        answer, result = annotate(source, stub)
        assert answer["status"] == "annotated" and not answer["without"] and result != source, (name, answer)
        assert source.count(b"\n") == result.count(b"\n") and bare(result, ast.parse(result)) == source
        a, b = same_program(source, result)
        for call in CALLS[name]:
            assert ends(a, call) == ends(b, call), (name, call)
        for f in answer["functions"]:  # what must differ, or the two texts would be compared with themselves
            f, g = getattr(a, f), getattr(b, f)
            assert not f.__annotations__ and all(isinstance(t, str) for t in g.__annotations__.values()) and g.__annotations__
        # Two passes are one, also with an interface that says of which text it is.
        marked = b"# source: " + hashlib.sha256(source).hexdigest().encode() + b"\n" + stub
        made = record(source, marked)
        assert annotate(source, marked, record=made)[1] == result and annotate(result, marked, record=made)[1] == result and annotate(result, stub)[1] == result
        print("written:", name, answer["functions"], len(CALLS[name]), "calls")


def record(source, stub):
    return json.dumps(dict(source=hashlib.sha256(source).hexdigest(), interface=hashlib.sha256(stub).hexdigest())).encode()


def test_record():
    """An interface that says of which text it is, or whose record does, is refused once it was changed: `int` that became `str`."""
    marked = b"# source: " + hashlib.sha256(F).hexdigest().encode() + b"\n" + G
    other = marked.replace(b"n: int", b"n: str")
    assert annotate(F, marked, record=record(F, marked))[1]
    for source, stub, made in [(F, other, record(F, marked)), (F, G.replace(b"n: int", b"n: str"), record(F, G)), (F, other, None), (F, marked, None), (F, G, record(F + b"\n", G)),
                               (F + b"\n", marked, record(F + b"\n", marked)), (F, G, b"{"), (F, G, b"[]"), (F, G, b"{}")]:
        answer, result = annotate(source, stub, record=made)
        assert result is None and [r["word"] for r in answer["refused"]] == ["interface-stale"], (stub, made)
    # The command finds the record beside the interface.
    with tempfile.TemporaryDirectory() as folder:
        source, stub, to = Path(folder, "m.py"), Path(folder, "m.pyi"), Path(folder, "n.py")
        source.write_bytes(F)
        Path(folder, "m.interface.json").write_bytes(record(F, marked))
        for text, code in (marked, 0), (other, 1):
            stub.write_bytes(text)
            assert subprocess.run([sys.executable, "-m", "pastalean.annotate", source, stub, "--to", to, "--check", SAME], capture_output=True).returncode == code and to.exists() == (not code)
            to.unlink(missing_ok=True)


#: Stands for the producer, which makes the interface of `F` again: it is `G`, with the digest of the source above it.
PRODUCER = """import hashlib, pathlib, sys
folder, source = map(pathlib.Path, sys.argv[1:])
made = b"# source: " + hashlib.sha256(source.read_bytes()).hexdigest().encode() + b"\\n" + %r
beside = [folder / (source.stem + end) for end in (".pyi", ".interface.json")]
if beside[0].read_bytes() != made or hashlib.sha256(made).hexdigest().encode() not in beside[1].read_bytes():
    sys.exit("another byte")
"""
SAME = f"{sys.executable} -c 'import sys; sys.argv[1:]' {{folder}} {{source}}"


def test_checked():
    """The interface and its record changed together: only who makes it again sees it. Nobody has, and nobody says that it is by hand: refused."""
    marked = b"# source: " + hashlib.sha256(F).hexdigest().encode() + b"\n" + G
    both = marked.replace(b"n: int", b"n: str")
    assert annotate(F, both, record=record(F, both))[1], "the record alone does not see it"
    for stub, made, how in [(G, None, "nobody"), (marked, record(F, marked), "nobody"), (marked, record(F, marked), "by hand"), (G, record(F, G), "by hand")]:
        answer, result = tool_.annotate(F, stub, None, made, None if how == "nobody" else how)
        assert result is None and [r["word"] for r in answer["refused"]] == ["interface-unchecked"], (stub, how)
    with tempfile.TemporaryDirectory() as folder:
        source, stub, to, producer = (Path(folder, n) for n in ("m.py", "m.pyi", "n.py", "again.py"))
        source.write_bytes(F)
        producer.write_text(PRODUCER % G)
        again = f"{sys.executable} {producer} {{folder}} {{source}}"
        for text, how, word in [(marked, ["--check", again], None), (both, ["--check", again], "another byte"), (both, [], None), (both, ["--by-hand"], "a tool made it"),
                                (marked, ["--check", f"{sys.executable} {producer}"], "names no"), (marked, ["--check", "/nowhere {folder} {source}"], "does not run"),
                                (marked, ["--check", "'{folder} {source}"], "is not read"),
                                (marked, ["--check", f"{sys.executable} -c 'import sys; open(sys.argv[2], \"a\").write(\"#\")' {{folder}} {{source}}"], "a file changed")]:
            source.write_bytes(F)
            stub.write_bytes(text)
            Path(folder, "m.interface.json").write_bytes(record(F, text))
            ran = subprocess.run([sys.executable, "-m", "pastalean.annotate", source, stub, "--to", to, *how], capture_output=True, text=True)
            answer = json.loads(ran.stdout)
            good = text == marked and word is None
            assert ran.returncode == (not good) and to.exists() == good, (how, ran)
            assert good or [r["word"] for r in answer["refused"]] == ["interface-unchecked"] and (word or "") in str(answer["refused"][0]["detail"]), answer
            to.unlink(missing_ok=True)


def test_a_check_that_writes():
    """The record that the check makes, the interface that it takes away, a module beside that it changes, the result that it makes."""
    for does, code in ((f"echo {{}} > m.interface.json", 1), ("rm m.pyi", 1), ("echo > beside.py", 1), ("echo > n.py", 2), ("true", 0)):
        with tempfile.TemporaryDirectory() as folder:
            source, stub, to = (Path(folder, n) for n in ("m.py", "m.pyi", "n.py"))
            source.write_bytes(F)
            stub.write_bytes(G)
            ran = subprocess.run([sys.executable, "-m", "pastalean.annotate", source, stub, "--to", to, "--check", f"sh -c 'cd $0 && {does}' {{folder}} {{source}}"], capture_output=True, text=True)
            assert ran.returncode == code and "Traceback" not in ran.stderr and (to.exists() and b"def" in to.read_bytes()) == (code == 0), (does, ran)
            assert code != 1 or "a file changed" in ran.stdout, ran


def test_two_lists_that_are_one():
    source, stub = b"def f(xs, ys):\n    xs.append(1)\n    return ys.pop(0)\n", b"def f(xs: list[int], ys: list[int]) -> int: ...\n"
    a, b = same_program(source, annotate(source, stub)[1])
    for xs in ([], [5]):
        same, other = list(xs), list(xs)
        assert a.f(same, same) == b.f(other, other) and same == other


def test_admitted():
    for label, source, stub, header in ADMITTED:
        answer, result = annotate(source, stub)
        assert result is not None and header in result.decode(), (label, answer, result)
        same_program(source, result)
        assert annotate(result, stub)[1] == result, label
    _, result = annotate(F + b"\n\ndef g(k):\n    return k\n", G)
    assert b"def g(k):" in result


def test_refused():
    met = set()
    for label, source, stub, word, *beside in REFUSED:
        answer, result = annotate(source, stub, *beside)
        found = {r["word"]: r for r in answer["refused"]}
        assert answer["status"] == "refused" and result is None and answer["result"] is None, label
        assert word in found, (label, list(found))
        pyi = found[word]["pyi"]
        assert pyi == ("no" if word in NOT_JUSTIFIED else "others" if word.startswith("decorator") else "yes"), (label, pyi)
        met.add(word)
    assert met | {"interface-unchecked"} == set(WORDS), set(WORDS) - met  # `test_checked`
    assert next(r for r in annotate(*REFUSED[10][1:3], REFUSED[10][4])[0]["refused"])["detail"] == "noisy:1"


def test_what_a_client_would_see():
    """The programs that read their own annotations, with an ordinary call: with the types in the header, `f(1)` gives something else, or prints another warning."""
    for label, source, stub, word, *_ in REFUSED:
        if stub is ONE:
            noted = source.replace(b"def f(n):", b'def f(n: "int") -> "object":')
            assert b"tations__" not in source or repr(module(source)[0].f(1)) != repr(module(noted)[0].f(1)), label
    shown = []
    for text in ("def f(n='\\d'):\n    pass\n", "def f(n: \"str\"='\\d'):\n    pass\n"):
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "m.py").write_text(text)
            shown.append(subprocess.run([sys.executable, "m.py"], cwd=folder, capture_output=True, text=True).stderr)
    assert "Warning" in shown[0] and shown[0] != shown[1]


def test_what_each_refusal_avoids():
    """Without the refusal, a program would see the annotation: names in the place of texts, or a text all the same."""
    prints = READING.replace(b"g.__annotations__ and g", b"print(g.__annotations__) or g")
    assert module(prints + F)[1] != module(prints + F.replace(b"(xs, n)", b'(xs: "list[int]", n: "int") -> "int"'))[1]
    named = F.replace(b"(xs, n)", b"(xs: Vector, n)")
    # Five lines in the place of one, for a tracer of the import.
    lines, noted = b"def f(\n    xs,\n    n\n):\n    return xs[n]\n", b'def f(\n    xs: "list[int]",\n    n: "int"\n) -> "int":\n    return xs[n]\n'
    assert events(lines) != events(noted)
    module(F)
    try:
        module(named)
        raise AssertionError("the name was found")
    except NameError:
        pass
    # A client that reads them: no rule on the source can see it. It is supposed (`docs/annotate.md`), and here is the difference.
    client = "len(f.__annotations__)"
    a, b = module(F)[0], module(annotate(F, G)[1])[0]
    assert (eval(client, vars(a)), eval(client, vars(b))) == (0, 3)


def test_types():
    good = ["int", "None", "list[int]", "list[list[int]]", "int | None", "list[int | str] | None", "object"]
    assert all(read_type(t) is not None for t in good)
    bad = ["", " int", "int ", "list[ int ]", "int|None", "'int'", '"', "list['int']", "int\n", "int\\\n", "int\r", "int#", "list[int,]", "a", "(int)", "int | (int | None)", "list", "1", "int;int", "list[*int]"]
    assert [t for t in bad if read_type(t) is not None] == ["list"]


def test_command():
    with tempfile.TemporaryDirectory() as folder:
        source, stub, to = Path(folder, "m.py"), Path(folder, "m.pyi"), Path(folder, "n.py")
        tool = [sys.executable, "-m", "pastalean.annotate", source, stub, "--by-hand", "--to"]
        for text, code in (F, 0), (b"import noisy\n\n\n" + F, 1):
            source.write_bytes(text)
            Path(folder, "noisy.py").write_bytes(b"print('here')\n")
            stub.write_bytes(G)
            os.utime(source, ns=(1, 1))
            ran = subprocess.run([*tool, to], capture_output=True, text=True)
            assert ran.returncode == code and json.loads(ran.stdout)["status"] == ("refused" if code else "annotated"), ran.stderr
            assert source.read_bytes() == text and source.stat().st_mtime_ns == 1 and to.exists() == (not code)
            to.unlink(missing_ok=True)
        # No file is written over: not the source, not by another name, not one that is there.
        os.link(source, to)
        Path(folder, "o.py").symlink_to(source)
        for there in source, to, stub, Path(folder, "o.py"):
            assert subprocess.run([*tool, there], capture_output=True).returncode == 2
        assert source.read_bytes() == text and stub.read_bytes() == G


def test_strict():
    """The rules read a type in a text as the type."""
    with Session() as session:
        path, stub = MODULES["shelf"]
        source = path.read_bytes()
        _, result = annotate(source, stub)
        names = result.replace(b'"', b"")
        (no, _), (a, x), (b, y) = map(session.strict_candidate, (source, names, result))
        assert no["reason"] == "entry-type-missing" and a["status"] == b["status"] == "candidate", (a, b)
        assert x.lean_code == y.lean_code and a["certificate"] == b["certificate"] and a["proved"] == b["proved"]
        for one, two in (b"def f(n: int) -> int:\n    return n + 1\n", b"def f(n: 'int') -> \"int\":\n    return n + 1\n"), \
                        (b"def f(xs: list[int], v: int) -> int:\n    xs[0] = v\n    return v\n", b"def f(xs: 'list[int]', v: int) -> int:\n    xs[0] = v\n    return v\n"):
            (a, x), (b, y) = session.strict_candidate(one), session.strict_candidate(two)
            assert a["status"] == b["status"] == "candidate" and x.lean_code == y.lean_code, (a, b)
        for text in b"def f(n: 'Vector') -> int:\n    return n + 1\n", b"def f(n: ' int') -> int:\n    return n + 1\n":
            assert session.strict_candidate(text)[0]["status"] == "refused", text


if __name__ == "__main__":
    for name, test in list(globals().items()):
        if name.startswith("test_") and callable(test):
            test()
            print("ok", name)
