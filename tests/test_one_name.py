"""One name for two things (`src/transpile/one_name.py`): a loop variable read after its loop where a name around the function has it, a variable that is a
boolean and then a number. Refused with a reason; what is beside does as in Python."""
import contextlib
import io

from pastalean import Session
from pastalean.backend.lean import run_program

LOOPS = [
    "i = 7\ndef f(xs: list[int]) -> int:\n    for i in xs:\n        pass\n    return i\n#f([1, 2])",
    "i = 7\ndef f(n: int) -> int:\n    for x in range(n):\n        for i in range(x + 1):\n            pass\n        n += i\n    return n\n#f(3)",
    "i = 7\ndef f(xs: list[int]) -> int:\n    for k, i in enumerate(xs):\n        pass\n    return sum([i for y in xs])\n#f([1, 2])",
    "def i() -> int:\n    return 7\n\ndef f(xs: list[int]) -> int:\n    for i in xs:\n        pass\n    return i\n#f([1, 2])",
    "def f(i: int, xs: list[int]) -> int:\n    def g() -> int:\n        for i in xs:\n            pass\n        return i\n    return g() + i\n#f(3, [1, 2])",
]
TYPES = [
    "def f(x: bool, xs: list[int]) -> int:\n    t = 0\n    for x in xs:\n        t += x\n    return t\n#f(True, [4, 5])",
    "def f(x: bool, xs: list[int]) -> int:\n    for x in xs:\n        pass\n    return x\n#f(True, [4, 5])",
    "def f(n: int) -> str:\n    x = 3\n    x = n > 1\n    return str(x)\n#f(6)",
    "def f(xs: list[int]) -> str:\n    x = False\n    for y in xs:\n        x = y\n    return str(x)\n#f([])",
    "def g(n: int) -> bool:\n    return n > 1\n\ndef f(n: int) -> str:\n    x = 3\n    x = g(n)\n    return str(x)\n#f(6)",
]
RIGHT = [
    "i = 7\ndef f(xs: list[int]) -> int:\n    i = 0\n    for i in xs:\n        pass\n    return i\n#f([1, 2]) f([])",
    "def f(i: int, xs: list[int]) -> int:\n    for i in xs:\n        pass\n    return i\n#f(9, [1, 2]) f(9, [])",
    "i = 7\ndef f(xs: list[int]) -> int:\n    for i in xs:\n        pass\n    return sum(i for i in xs)\n#f([1, 2])",
    "i = 7\ndef f(xs: list[int]) -> int:\n    t = 0\n    for i in xs:\n        t += i\n    for i in xs:\n        t += i * 2\n    return t\n\ndef g() -> int:\n    return i\n#f([1, 2]) g()",
    "def f(x: bool, xs: list[bool]) -> int:\n    t = 0\n    for x in xs:\n        t += 1 if x else 0\n    return t\n#f(True, [False, True])",
    "def f(n: int) -> str:\n    x = n > 1\n    x = not x\n    y = n\n    y += 1\n    return str(x) + str(y)\n#f(6) f(0)",
    # a field and a method take the object: these names do not stand for what the text uses
    "class User:\n    def __init__(self, V: int, default: int):\n        self.V = V\n        self.default = default\n        self._heap = [V]\n\n    def above(self) -> bool:\n        return self.V > self.default and len(self._heap) > 0\n\n    def none(self) -> int:\n        return self.default if self.above() else 0\n\ndef f(n: int) -> int:\n    u = User(n, 3)\n    return u.none() + u.V\n#f(5) f(1)",
]


def main():
    for heap in (False, True):
        with Session(mode="run", best_effort=False, heap=heap) as s:
            for programs, why in ((LOOPS, "after its loop"), (TYPES, "a boolean and a number"), (RIGHT, None)):
                for program in programs:
                    source, calls = program.rsplit("\n#", 1)
                    calls = calls.replace(") ", ")\n").split("\n")
                    text = source + '\n\nif __name__ == "__main__":\n' + "".join(f"    print({c})\n" for c in calls)
                    result = s.translate(text)
                    if why:
                        assert not result.ok and why in result.error, (text, result)
                        continue
                    assert result.ok, (text, result.error)
                    with contextlib.redirect_stdout(io.StringIO()) as out:
                        exec(text, {"__name__": "__main__"})
                    run = run_program(result.lean_code, timeout=300)
                    assert run.ok and run.stdout == out.getvalue(), (heap, text, run, out.getvalue(), result.lean_code)
    print(f"{len(LOOPS)} loop variables and {len(TYPES)} booleans refused; {len(RIGHT)} programs beside do as in Python, by value and with a heap")


if __name__ == "__main__":
    main()
