"""One name for two things (`src/transpile/one_name.py`): a variable read after the loop or the branch that binds it, where a name around the function has it,
is refused or right; one that is a boolean and a number is refused where it is seen. What is beside does as in Python."""
import collections
import contextlib
import io
import re

from pastalean import Session
from pastalean.backend.lean import run_program

#: Lean would read the `w` around. `W` stands for what is there: 7.
AROUND = ["w = 7", "def w() -> int:\n    return 7"]
LOOPS = [
    "return w", "return sum([w for y in xs])", "return sum([1 for w in range(w)])", "t = 0\n    for w in range(w):\n        t += 1\n    return t", "g = lambda w=w: w\n    return g()",
    "def g(k: int, w: int = w) -> int:\n        return w\n    return g(0)", "def g() -> int:\n        return w\n    return g()", "while w > 1:\n        w -= 1\n    return w",
]
OTHER_LOOPS = [
    "w = 7\ndef f(xs: list[int]) -> int:\n    t = sum([w for w in xs])\n    for w in xs:\n        pass\n    return w\n#f([1, 2])",
    "w = 7\ndef f(xs: list[int]) -> int:\n    for w in xs:\n        pass\n    t = w\n    w = 0\n    for w in xs:\n        pass\n    return t\n#f([1, 2])",
    "w = 7\ndef f(xs: list[int]) -> int:\n    for w in xs:\n        pass\n    match len(xs):\n        case 2 if w > 5:\n            return 1\n        case _:\n            return 0\n#f([1, 2])",
    "w = 7\ndef f(xs: list[int]) -> int:\n    g = lambda k: w + k\n    for w in xs:\n        pass\n    return g(0)\n#f([1, 2])",
    "def f(xs: list[int]) -> int:\n    def w() -> int:\n        return 7\n    if len(xs) > 1:\n        def w() -> int:\n            return 3\n    return w()\n#f([1, 2])",
    "def w(a: int, b: int) -> int:\n    return 7\n\ndef f(xs: list[int]) -> int:\n    if len(xs) > 1:\n        from math import gcd as w\n    return w(4, 6)\n#f([1, 2])",
    "i = 7\ndef f(n: int) -> int:\n    for x in range(n):\n        for i in range(x + 1):\n            pass\n        n += i\n    return n\n#f(3)",
    "def f(w: int, xs: list[int]) -> int:\n    def g() -> int:\n        for w in xs:\n            pass\n        return w\n    return g() + w\n#f(3, [1, 2])",
    "class A:\n    @staticmethod\n    def w() -> int:\n        return 7\n\n    @staticmethod\n    def g(xs: list[int]) -> int:\n        for w in xs:\n            pass\n        return w\n#A.g([1, 2])",
    "class A:\n    w = 7\n\n    @staticmethod\n    def g(xs: list[int]) -> int:\n        for w in xs:\n            pass\n        return w\n#A.g([1, 2])",
    "def w() -> int:\n    return 7\n\ndef f(xs: list[int]) -> int:\n    if len(xs) > 1:\n        def w() -> int:\n            return 3\n    return w()\n#f([1, 2])",
    "def f(xs: list[int]) -> int:\n    for w in xs:\n        pass\n    if len(xs) > 5:\n        w = 0\n    return w\n#f([1, 2])",
    "def f(xs: list[int]) -> int:\n    t = 0\n    while t < 5:\n        for w in xs:\n            if w > 1:\n                break\n        t += w\n    return t\n#f([1, 2])",
    "def f(xs: list[int]) -> int:\n    def g() -> int:\n        return w\n    for w in xs:\n        pass\n    return g()\n#f([1, 2])",
    "def f(xs: list[int]) -> int:\n    for id in xs:\n        pass\n    return id\n#f([1, 2])",
]
#: Values of `x` after `x = 3`, and what comes before `f`.
BOOLEANS = ["n > 1", "any([n > 1])", "'ab'.startswith('a')", "isinstance(n, int)", "True if n > 1 else 4", "n - n or n > 1", "[n > 1, n > 2][0]", "{'a': n > 1}['a']", "B", "g(n)", "h(n)", "not n",
            "A(n).big()"]
BEFORE = """B = True

class A:
    def __init__(self, k: int):
        self.k = k

    def big(self) -> bool:
        return self.k > 1

def g(n: int) -> bool:
    return n > 1

def h(n: int):
    return n > 1

"""
SEEN = ["return str(x)", "return f'{x}'", "print(x)\n    return ''", "return str([x])", "y = x\n    return str(y)", "return str(x and n)", "return str(x is True)", "return str(min(x, 5))",
        "return str({1: n}.get(x)) + str({5: 5, x: 4})", "d = {5: 5}\n    d[x] = 4\n    return str(d)"]
CALM = ["return 'a' if x else 'b'", "while x and n > 0:\n        n -= 1\n    return str(n)", "return str(x + n * x)", "return str(x == 1 or x > n)", "return 'ab'[x % 2]", "return str(int(x))", "return str([k for k in range(n) if x])", "return str(abs(x) + 1)",
        "return str([4, 5, 6, 7][x])", "s = [n, n + 1, 3, 4]\n    s[x] = 9\n    return str(s[x])", "return str([1, 2, 3][x:])", "return str(min(x, 5) + 1)", "return str(sum([x, 2]))"]
NO_CELLS = ['if __name__ == "__main__":\n    xs', "str([4, 5, 6, 7][x])", "str([1, 2, 3][x:])", "str(min(x, 5) + 1)", "str(sum([x, 2]))"]
TYPES = [
    "def g(k: int) -> str:\n    return str(k)\n\ndef f(n: int) -> str:\n    x = 0\n    x = n > 1\n    return g(x)\n#f(5)",
    "def g(k: int) -> int:\n    return k\n\ndef f(n: int) -> int:\n    x = 0\n    x = n > 1\n    return g(x)\n#f(5)",
    "def f(x: bool, xs: list[int]) -> str:\n    xs.append(1)\n    x = 3\n    return str(x)\n#f(True, [5])",
    "def f(x: bool, n: int) -> str:\n    if n > 1:\n        x = n\n    return str(x)\n#f(True, 5) f(True, 0)",
    "def f(x: bool, n: int) -> str:\n    x = n\n    return str(x)\n#f(True, 6)",
    "def f(x: bool, n: int) -> str:\n    x = n\n    if x > 9:\n        raise ValueError(x)\n    return str(x)\n#f(True, 6)",
    "def f(x: bool, n: int) -> str:\n    y = x\n    x = n\n    return str(y) + str(x)\n#f(True, 6)",
    "def f(x: bool, n: int) -> str:\n    x = n if n > 9 else x\n    return str(x)\n#f(True, 6)",
    "def f(x: bool, n: int) -> str:\n    x = x or n\n    return str(x)\n#f(True, 6)",
    "def g(k: int) -> int:\n    return k + 1\n\ndef f(n: int) -> str:\n    def g(k: int) -> str:\n        return str(k)\n    x = 3\n    x = n > 1\n    return g(x)\n#f(5)",
    "def g(k: int) -> int:\n    return k + 1\n\ndef f(n: int) -> str:\n    g = lambda k: str(k)\n    x = 3\n    x = n > 1\n    return g(x)\n#f(5)",
    "def f(n: int) -> str:\n    def sum(k: list[int]) -> str:\n        return str(k)\n    x = 3\n    x = n > 1\n    return sum([x, 2])\n#f(5)",
    "def f(n: int) -> str:\n    def min(k: list[int]) -> int:\n        return len(str(k))\n    x = 3\n    x = n > 1\n    return str(min([x, 2]) + 1)\n#f(5)",
    "def f(n: int) -> str:\n    def abs(k: int) -> str:\n        return str(k)\n    x = 3\n    x = n > 1\n    return abs(x)\n#f(5)",
    "def g(a: int, /, b: int, c: int = 4) -> str:\n    return str(b)\n\ndef f(n: int) -> str:\n    x = 3\n    x = n > 1\n    return g(1, x)\n#f(5)",
    "def g(k: int) -> tuple[int, bool]:\n    return k, k > 1\n\ndef f(n: int) -> str:\n    a, x = g(n)\n    x |= n > 9\n    return str(x)\n#f(6)",
    "def f(x, n: int) -> str:\n    x |= n > 9\n    return str(x)\n#f(True, 6)",
    "def show(h):\n    def of(k: int) -> int:\n        print(k)\n        return h(k)\n    return of\n\n@show\ndef g(k: int) -> int:\n    return k + 1\n\ndef f(n: int) -> str:\n    x = 3\n    x = n > 1\n    return str(g(x))\n#f(5)",
    "class C:\n    def __enter__(self) -> dict[int, int]:\n        return {5: 5}\n\n    def __exit__(self, a, b, c):\n        return None\n\ndef h(d: list[int]) -> int:\n    return d[0]\n\ndef f(n: int) -> str:\n    x = 3\n    x = n > 1\n    with C() as d:\n        d[x] = 2\n        return str(d)\n#f(5)",
    # The same name is a list in one function, and a dict in the module.
    "d = {5: 5}\n\ndef g(d: list[int]) -> int:\n    return d[0]\n\ndef f(n: int) -> str:\n    x = 0\n    x = n > 1\n    d[x] = 4\n    return str(d)\n#f(5)",
    "def f(n: int) -> str:\n    x = 3\n    x = n > 1\n    d: dict[int, int] = {}\n    d[x] = 2\n    return str(d)\n#f(6)",
    "def f(x: bool, xs: list[int]) -> int:\n    t = 0\n    for x in xs:\n        t += x\n    return t\n#f(True, [4, 5])",
    "def f(x: bool, xs: list[int]) -> int:\n    for x in xs:\n        pass\n    return x\n#f(True, [4, 5])",
    "def f(xs: list[int]) -> str:\n    x = False\n    for y in xs:\n        x = y\n    return str(x)\n#f([])",
    "def f(n: int) -> str:\n    x = 5\n    for x in [n > 1, n > 9]:\n        pass\n    return str(x)\n#f(6)",
    "def f(n: int) -> str:\n    x = 1.5\n    x = n > 2\n    return str(x)\n#f(6)",
    "def f(n: int) -> str:\n    x, y = 1, 2\n    x, y = n > 2, n\n    return str(x) + str(y)\n#f(6)",
    "def f(n: int) -> str:\n    x = True\n    x += 1\n    x &= n > 2\n    return str(x)\n#f(6)",
]
RIGHT = [
    "def g(k: int) -> int:\n    return k + 1\n\ndef f(n: int) -> int:\n    x = 0\n    x = n > 1\n    return g(x)\n#f(5)",
    "def f(xs: list[int], s: str, n: int) -> str:\n    x = 0\n    x = n > 1\n    return s[x] + str(xs[x])\n#f([4, 5], 'ab', 3)",
    "def g(k: int) -> int:\n    t = 0\n    for i in range(k):\n        t += i + 1\n    return t\n\ndef f(n: int) -> int:\n    x = 0\n    x = n > 1\n    for i in range(x):\n        n += g(x)\n    return n\n#f(5)",
    "def f(n: int) -> int:\n    r = 0\n    r |= n > 1\n    r |= (n > 3) << 1\n    return r\n#f(5)",
    "def f(n: int) -> int:\n    return n\n\nif __name__ == \"__main__\":\n    xs = [f(4), 5]\n    flag = 0\n    flag = xs[0] > 1\n    print(xs[flag])\n#",
    "def f(xs: list[int]) -> str:\n    s = 0\n    for e in xs:\n        s += e\n    try:\n        s = 10 // (s - 3)\n    except ZeroDivisionError as e:\n        return str(e)\n    return str(s)\n#f([1, 2]) f([5])",
    "def f(xs: list[int]) -> int:\n    t = 0\n    for w in xs:\n        t += w\n    match t:\n        case 3:\n            return 1\n        case w:\n            return w\n#f([1, 2]) f([5])",
    "def f(xs: list[int]) -> str:\n    found = 0\n    for x in xs:\n        found = found or x > 3\n    return 'a' if found else 'b'\n#f([1, 5]) f([1])",
    "def f(n: int) -> int:\n    return n + 1\n\nx = 2\ny = x > 1\nz = 0\nfor i in range(4):\n    z += i\n#f(2)",
    "i = 7\ndef f(xs: list[int]) -> int:\n    i = 0\n    for i in xs:\n        pass\n    return i\n#f([1, 2]) f([])",
    "def f(i: int, xs: list[int]) -> int:\n    for i in xs:\n        pass\n    return i\n#f(9, [1, 2]) f(9, [])",
    "i = 7\ndef f(xs: list[int]) -> int:\n    for i in xs:\n        pass\n    return sum(i for i in xs)\n#f([1, 2])",
    "i = 7\ndef f(xs: list[int]) -> int:\n    t = 0\n    for i in xs:\n        t += i\n    for i in xs:\n        t += i * 2\n    return t\n\ndef g() -> int:\n    return i\n#f([1, 2]) g()",
    "i = 9\ndef f(xs: list[int]) -> int:\n    t = 0\n    for i in xs:\n        t += i\n    i = 0\n    while i < 3:\n        i += 1\n    return t + i\n#f([1, 2]) f([]) i",
    "i = 9\ndef f(xs: list[int]) -> int:\n    if len(xs) > 1:\n        for i in xs:\n            pass\n    i = xs[0]\n    def g(i: int) -> int:\n        return i + 1\n    return g(i)\n#f([1, 2]) i",
    "def f(x: bool, xs: list[bool]) -> int:\n    t = 0\n    for x in xs:\n        t += 1 if x else 0\n    return t\n#f(True, [False, True])",
    "def f(n: int) -> str:\n    x = n > 1\n    x = not x\n    y = n\n    y += 1\n    return str(x) + str(y)\n#f(6) f(0)",
    "def f(xs: list[int]) -> str:\n    found = 0\n    ok = True\n    for x in xs:\n        if x > 3:\n            found = True\n        ok &= x < 9\n    if found and ok:\n        return 'a'\n    return 'b'\n#f([1, 5]) f([1])",
    # a field and a method take the object: these names do not stand for what the text uses
    "class User:\n    def __init__(self, V: int, default: int):\n        self.V = V\n        self.default = default\n        self._heap = [V]\n\n    def above(self) -> bool:\n        return self.V > self.default and len(self._heap) > 0\n\n    def none(self) -> int:\n        return self.default if self.above() else 0\n\ndef f(n: int) -> int:\n    u = User(n, 3)\n    return u.none() + u.V\n#f(5) f(1)",
]


def calm(value, use):
    return f"{BEFORE}def f(n: int) -> str:\n    x = 3\n    if n > 0:\n        x = {value}\n    {use}\n#f(6) f(1) f(0)"


def ran(s, program, may_refuse=False):
    """Does the program do as in Python? `None` when it is refused, here or by Lean."""
    source, calls = program.rsplit("\n#", 1)
    text = source if not calls else source + '\n\nif __name__ == "__main__":\n' + "".join(f"    print({c})\n" for c in re.sub(r"(?<=[)]) ", "\n", calls).split("\n"))
    result = s.translate(text)
    if not result.ok:
        assert may_refuse, (text, result.error)
        return result.error
    with contextlib.redirect_stdout(io.StringIO()) as out:
        exec(text, {"__name__": "__main__"})
    run = run_program(result.lean_code, timeout=300)
    if may_refuse and not run.ok:
        return "Lean"
    assert run.ok and run.stdout == out.getvalue(), (text, run, out.getvalue(), result.lean_code)
    return None


def main():
    loops = [f"{a}\n\ndef f(xs: list[int]) -> int:\n    for w in xs:\n        pass\n    {b}\n#f([1, 2])" for a in AROUND for b in LOOPS] + OTHER_LOOPS
    ends = collections.Counter()
    for heap in (False, True):
        with Session(mode="run", best_effort=False, heap=heap) as s:
            for program in loops[heap::1 + 3 * heap]:
                ends["refused" if ran(s, program, True) else "right"] += 1
            result = s.translate("w = 7\nif __name__ == '__main__':\n    for w in [1, 2]:\n        pass\n    print(w)\n")
            assert not result.ok and "after its loop" in result.error, result
            for text in ("    ok = 0\n    for i in range(3):\n        ok = i > 1\n    print(ok)\n", "    x = 3\n    x = 4 > 1\n    print(f'{x}')\n"):
                result = s.translate(f"if __name__ == '__main__':\n{text}")
                assert not result.ok and "a boolean and a number" in result.error, (text, result)
            seen = [calm(v, SEEN[0]) for v in BOOLEANS] + [calm(BOOLEANS[0], u) for u in SEEN] + TYPES
            for program in seen:
                assert "a boolean and a number" in str(ran(s, program, True)), program
            for program in RIGHT + [calm("n > 1", u) for u in CALM[heap::1 + 2 * heap]]:
                # On the heap, the emitted text of a list that no signature names has no instance for its cells: Lean refuses it.
                without = heap and any(x in program for x in NO_CELLS)
                assert ran(s, program, without) in (None, "Lean"), program
    print(f"{len(loops)} variables read out of their loop or branch: {dict(ends)}, none wrong; {len(seen)} booleans that become numbers refused; "
          f"{len(RIGHT) + len(CALM)} programs beside do as in Python")


if __name__ == "__main__":
    main()
