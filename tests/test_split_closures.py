"""A split is refused when a function of the file captures a variable (`src/split.py`, `captures`), and `captures` says what
CPython 3.12 does: a function has free variables when its code object has `co_freevars`.

`transfers/turnstile.py` and `transfers/tasting.py` were chosen before the rule (`docs/transfers.md`)."""
import json
import os
import subprocess
import textwrap
import warnings
from pathlib import Path

from pastalean import Session
from pastalean.split import captures, split

HERE = Path(__file__).resolve().parent / "transfers"
CPYTHON = os.environ.get("CPYTHON", "python3.12")
HEAD = '''def total(xs: list[int]) -> int:
    i, acc = 0, 0
    while i < len(xs):
        acc += xs[i]
        i += 1
    return acc


def read(xs, gate):
    n = total(xs)
    return n + gate.value


'''

#: What the file has besides, and whether that is refused: the name that is captured.
FILES = {
    "a property that reads its instance": ("class A:\n    @property\n    def value(self):\n        return self.n\n", None),
    "a class made in a function": ("def make():\n    class A:\n        @property\n        def value(self):\n            return seen\n    return A()\n\nseen = 3\n", None),
    "a function in a function, with its own variables": ("def make(k):\n    def value(k):\n        return k\n    return value\n", None),
    "a default value holds the object": ("def make(k):\n    return lambda self, k=k: k\n", None),
    "comprehensions that run where they stand": ("def f(k, xs):\n    return [x + k for x in xs], {x + k for x in xs}, {x: k for x in xs}\n", None),
    "a function named as a comprehension": ("def f(k):\n    def listcomp(self):\n        return k\n    return listcomp\n", "k"),
    "a class body that reads the variable once": ("def make(k):\n    class A:\n        value = k\n    return A()\n", None),
    "a property": ("def make(seen):\n    class A:\n        @property\n        def value(self):\n            seen.append(1)\n            return 2\n    return A()\n", "seen"),
    "another attribute": ("def make(seen):\n    class A:\n        def other(self):\n            return seen\n    return A()\n", "seen"),
    "put in the class later": ("class A:\n    pass\n\ndef arm(k):\n    A.value = property(lambda self: k)\n", "k"),
    "a function that nothing calls": ("def out(k):\n    def inner():\n        return k\n    return 1\n", "k"),
    "a variable that is written": ("def out():\n    n = 0\n    def value(self):\n        nonlocal n\n        n += 1\n        return n\n    return value\n", "n"),
    "two functions between": ("def out(k):\n    def middle():\n        def value(self):\n            return k\n        return value\n    return middle\n", "k"),
    "super": ("class A:\n    pass\n\nclass B(A):\n    @property\n    def value(self):\n        return super().value\n", "__class__"),
    "a generator expression": ("class A:\n    @property\n    def value(self):\n        return (x + self.n for x in range(3))\n", "self"),
    "in a comprehension": ("def f(xs):\n    return [lambda self: x for x in xs]\n", "x"),
    "a method that is not asked for": ("class A:\n    def go(self, k):\n        return map(lambda x: x + k, [1])\n", "k"),
}

#: Of CPython: the free variables of each code object that is not a class body, for each file.
FREE = '''
import json, sys
def free(code):
    for c in code.co_consts:
        if hasattr(c, "co_freevars"):
            if c.co_freevars and c.co_flags & 2:
                yield from c.co_freevars
            yield from free(c)
print(json.dumps([sorted(set(free(compile(t, "f", "exec")))) for t in json.load(sys.stdin)]))
'''

#: The same of the files at the top of its library, each with its text.
LIBRARY = FREE[:FREE.index("print")] + '''
import os, pathlib
texts = [p.read_text("utf-8") for p in sorted(pathlib.Path(os.__file__).parent.glob("*.py"))]
print(json.dumps([(t, sorted(set(free(compile(t, "f", "exec", dont_inherit=True))))) for t in texts]))
'''


def main():
    said = {}
    for what, (more, name) in FILES.items():
        found = captures(HEAD + more)
        assert (found and found[2]) == name, (what, found)
        said[what] = name
    free = json.loads(subprocess.run([CPYTHON, "-c", FREE], input=json.dumps([HEAD + m for m, _ in FILES.values()]), text=True,
                                     capture_output=True, check=True).stdout)
    for (what, name), names in zip(said.items(), free, strict=True):
        assert (name in names) if name else not names, (what, name, names)
    # The library of this CPython: the two say the same of each file.
    files = json.loads(subprocess.run([CPYTHON, "-W", "ignore", "-c", LIBRARY], text=True, capture_output=True, check=True).stdout)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        for text, names in files:
            found = captures(text)
            assert (found and found[2]) in (names or [None]), (text[:200], found, names)
    with Session(mode="run", best_effort=False) as s:
        for what, (more, name) in FILES.items():
            info, code = split(s, (HEAD + more).encode(), "read")
            if name is None:
                assert info["status"] == "split" and code, (what, info)
            else:
                assert code is None and info["reason"] == "outside" and info["detail"].startswith("closure: ") and f"`{name}`" in info["detail"], (what, info)
        info, code = split(s, (HERE / "turnstile.py").read_bytes(), "ride")
        assert info["status"] == "split", info
        text = (HERE / "tasting.py").read_text()
        info, code = split(s, text.encode(), "score")
        assert code is None and info["detail"] == "closure: `verdict`, line 15, captures `notes`", info
        # The same class at the top of the file, where the list is a global name: nothing is captured, and the split is the one of before.
        body = text.split("def judge(notes, strict):\n", 1)
        made, rest = body[1].split("    return Judge()\n", 1)
        info, code = split(s, (body[0] + "notes, strict = [], 1\n\n\n" + textwrap.dedent(made) + rest).encode(), "score")
        assert info["status"] == "split", info
    taken = sum(n is None for n in said.values())
    print(f"ok {taken} files split, {len(said) - taken} refused, as the code objects of CPython say; 2 transfers; the same of {len(files)} files of the library, {sum(bool(n) for _, n in files)} with such a function")


if __name__ == "__main__":
    main()
