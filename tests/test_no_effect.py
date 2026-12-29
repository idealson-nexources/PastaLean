"""Statements that would be translated to nothing (docs/trust.md): they do what Python does, or are refused with their
line. And the constructors of the heap mode, whose fields hold what the caller gave."""
import contextlib
import io

from pastalean.api import Session
from pastalean.backend.lean import run_program

LIST = "def f(n: int) -> int:\n    a = [1, 2, 3]\n"
FIELD = "class B:\n    def __init__(self) -> None:\n        self.a = 1\n\n"
BOX = "class Box:\n    def __init__(self, items: list[int]) -> None:\n        self.items = items\n\n"
#: `f(3)` is the same as in Python.
SAME = {
    "name": "def f(n: int) -> int:\n    a = n\n    b = a\n    del a\n    return b\n",
    "name again": "def f(n: int) -> int:\n    a = 1\n    del a\n    a = 2\n    return a\n",
    "name in a loop": "def f(n: int) -> int:\n    t = 0\n    for i in range(n):\n        x = i\n        t += x\n"
                      "        del x\n    return t\n",
    "key": "def f(n: int) -> int:\n    d = {1: 2, 3: 4}\n    del d[1]\n    return len(d)\n",
    "several": LIST + "    b = 2\n    del (a[0], b), a[0]\n    return a[0]\n",
    "annotation": "def f(n: int) -> int:\n    x: int\n    x = n\n    return x\n",
    "global": "g = 5\ndef f(n: int) -> int:\n    global g\n    return g\n",
    "import": "def f(n: int) -> int:\n    import math\n    return math.gcd(n, 6)\n",
}
#: The same, in value mode alone.
VALUE = {
    # the heap mode has no list as a default value: Lean refuses the text
    "default": "def h(a=[]):\n    a = list(a)\n    a.append(1)\n    return len(a)\n\ndef f(n: int) -> int:\n    h()\n"
               "    return h()\n",
    "slice": LIST + "    del a[0:2]\n    return len(a) * 10 + a[0]\n",
    "slice, crossed": LIST + "    del a[2:-2]\n    del a[-1:]\n    return len(a)\n",
    "nested": "def f(n: int) -> int:\n    d = [[1, 2], [3]]\n    del d[0][0]\n    return len(d[0]) * 10 + d[0][0]\n",
    "nonlocal": "def f(n: int) -> int:\n    t = 0\n    def h() -> None:\n        nonlocal t\n        t += n\n    h()\n"
                "    return t\n",
}
#: A field is the object that the caller gave.
HEAP = {
    "is": BOX + "def f(n: int) -> int:\n    xs = [n]\n    b = Box(xs)\n    return 1 if b.items is xs else 0\n",
    "writes": BOX + "def f(n: int) -> int:\n    xs = [n]\n    b = Box(xs)\n    xs.append(4)\n    b.items.append(5)\n"
                    "    b.items[0] = 9\n    return len(b.items) * 100 + len(xs) * 10 + xs[0]\n",
    "literal": BOX + "def f(n: int) -> int:\n    b = Box([1, 2])\n    b.items.append(5)\n    return len(b.items)\n",
    "dict": "class Box:\n    def __init__(self, d: dict[str, int], n: int) -> None:\n        self.d = d\n"
            "        self.n = n\n"
            "\ndef f(n: int) -> int:\n    d = {'a': 1}\n    b = Box(d, 2)\n    b.d['b'] = b.n\n    return len(d)\n",
    "derived": "class Box:\n    def __init__(self, items: list[int], k: int = 3) -> None:\n        self.items = items\n"
               "        self.size = len(items) * k\n        self.copy = list(items)\n\ndef f(n: int) -> int:\n"
               "    xs = [n]\n"
               "    b = Box(xs)\n    xs.append(1)\n    return b.size * 100 + len(b.copy) * 10 + len(b.items)\n",
    "statements": "class Box:\n    def __init__(self, items: list[int], k: int = 2) -> None:\n"
                  "        self.items = items\n"
                  "        self.t = 0\n        while k > 0:\n            self.items.append(k)\n            k -= 1\n"
                  "        if len(items) > 2:\n            return\n        self.t = 5\n\ndef f(n: int) -> int:\n"
                  "    xs = [n]\n    b = Box(xs)\n    c = Box([], 1)\n    return len(xs) * 100 + b.t * 10 + c.t\n",
    "method": BOX[:-1] + "    def add(self, more: list[int]) -> None:\n        self.items.append(len(more))\n"
              "        more.append(0)\n\ndef f(n: int) -> int:\n    xs = [n]\n    b = Box(xs)\n    b.add(xs)\n"
              "    return len(xs)\n",
}
#: What the reason must say.
REFUSED = [
    (FIELD + "def f(n: int) -> int:\n    b = B()\n    del b.a\n    return 1\n", "line 7: `del b.a`"),
    (LIST + "    del a[::2]\n    return len(a)\n", "line 3: `del a[::2]`"),
    ("def f(n: int) -> int:\n    a = 1\n    del a\n    return a\n", "line 3: `del a`"),
    ("def f(n: int) -> int:\n    if n > 0:\n        del n\n    return n\n", "line 4 may read it"),
    ("def f(n: int) -> int:\n    t = 0\n    for i in range(n):\n        if i > 1:\n            t += n\n        del n\n"
     "    return t\n", "line 6: `del n`"),
    ("def f(n: int) -> int:\n    del a\n    return n\n", "line 2: `del a`"),
    ("def f(n: int) -> int:\n    g = lambda: n\n    del n\n    return g()\n", "a function inside reads `n`"),
    ("def f(n: int) -> int:\n    t = 0\n    def h() -> None:\n        nonlocal t\n        del t\n    h()\n"
     "    return n\n",
     "line 5: `del t`"),
    ("a = 5\ndel a\ndef f(n: int) -> int:\n    return a\n", "line 2: `del a`"),
    ("a = [1, 2]\ndel a[0]\ndef f(n: int) -> int:\n    return len(a)\n", "a module variable is a constant"),
    ("a = [1]\na.append(2)\ndef f(n: int) -> int:\n    return len(a)\n", "line 2: `a.append(2)`"),
    ("import heapq\na = [1]\nheapq.heappush(a, 0)\ndef f(n: int) -> int:\n    return a[0]\n"
     "", "line 3: `heapq.heappush"),
    ("def h(a=[]):\n    a.append(1)\n    return len(a)\n\ndef f(n: int) -> int:\n    h()\n    return h()\n",
     "line 2: `a.append(1)` changes the default value"),
    ("def f(n: int) -> int:\n    x: int\n    return x\n", "line 2: `x` has an annotation"),
    ("def f(n: int) -> int:\n    import nosuchmodule\n    return n\n", "line 2: `import nosuchmodule`"),
    ("def f(n: int) -> int:\n    try:\n        from nosuchmodule import a\n    except ImportError:\n        return 2\n"
     "    return 1\n", "line 3: `from nosuchmodule import a`"),
    ("class B:\n    def __del__(self) -> None:\n        print('x')\n\ndef f(n: int) -> int:\n    b = B()\n"
     "    return 1\n",
     "line 2: `__del__`"),
    ("class B:\n    print('x')\n    def g(self) -> int:\n        return 1\n\ndef f(n: int) -> int:\n"
     "    return B().g()\n",
     "line 2: unsupported statement in class body"),
]
#: In value mode alone: the heap mode gives no list to `fill`.
REFUSED_VALUE = [("def fill(a: list[int]) -> None:\n    a.append(3)\n\na = [1]\nfill(a)\ndef f(n: int) -> int:\n"
                  "    return len(a)\n", "`fill` at the top of the module changes a")]


def main():
    failed, count = [], 0
    for heap in (False, True):
        with Session(mode="run", heap=heap, best_effort=False) as session:
            for name, source in {**SAME, **(HEAP if heap else VALUE)}.items():
                source += "\nif __name__ == '__main__':\n    print(f(3))\n"
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    exec(source, {"__name__": "__main__"})
                result = session.translate(source)
                run = result.ok and run_program(result.lean_code, timeout=120)
                if not run or not run.ok or run.stdout != out.getvalue():
                    failed.append(f"{name}, heap {heap}: {out.getvalue()!r}, {result.error or run}")
                count += 1
            for source, reason in REFUSED + ([] if heap else REFUSED_VALUE):
                try:
                    result = session.translate(source)
                    said = "" if result.ok else result.error
                except NotImplementedError as error:
                    said = str(error)
                if reason not in said:
                    failed.append(f"heap {heap}, not refused with {reason!r}: {source!r}: {said}")
    # what is refused is marked when the rest is translated
    with Session(mode="run", best_effort=True) as session:
        result = session.translate(REFUSED[0][0])
        if not result.degraded or not any("del b.a" in text for text in result.unsupported):
            failed.append(f"not marked: {result}")
    if failed:
        raise SystemExit("\n".join(failed))
    print(f"{count} programs as in Python, {len(REFUSED)} refused in both modes")


if __name__ == "__main__":
    main()
