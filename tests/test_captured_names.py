"""Variables of a program that have a name that the emitted text uses itself: `true`, `none`, `List`, `caught`, a function of the library, a word of Lean.
Each program does as in Python, or is refused, here or by Lean; it never gives something else (`src/transpile/taken_names.py`, `guardNames`).

  python3 test_captured_names.py [SEED [HOW MANY]]"""
import ast
import collections
import contextlib
import io
import keyword
import random
import re
import sys

from pastalean import Session
from pastalean.backend.lean import run_program
from pastalean.transpile.taken_names import TAKEN, Taken, rename

FIRST = ["true", "false", "none", "some", "default", "pure", "throw", "caught", "pyPrintArg", "PastaLean", "Bool", "List", "pyPrintIO", "pyLen", "decide"]
NAMES = sorted({*TAKEN, *FIRST, *"""pyAppend pyIter pyRange pyTruthy pyIntM pyFloorDiv readRefM modifyRefM allocM getItemM hc_List_Int __hc_l get set modify map mapM filter id hash run max succ zero
    fst snd ok err error result main Eq And Or Not Exists Fin Set Finset Function Real HMod Tactic fun let mut do have show then where instance inductive structure deriving
    namespace open end by at repeat unless variable theorem example abbrev macro notation exists forall calc catch self x""".split()})
NAMES = [n for n in NAMES if n.isidentifier() and not keyword.iskeyword(n)]
#: `V` is the name. Where it stands: a parameter, a local, a loop, a comprehension, a handler, a global, a function, a class, a member.
PROGRAMS = [
    "def f(V: bool, xs: list[int]) -> int:\n    for z in xs:\n        if z > 2:\n            break\n    else:\n        return 100\n    return 0\n#f(False, [1, 5]) f(True, [1]) f(True, [5])",
    "def f(n: int) -> int:\n    V = n > 3\n    while n > 0:\n        n -= 1\n        if n == 2:\n            break\n    else:\n        return 100 if V else 50\n    return 7 if V else 1\n#f(5) f(2) f(3)",
    "def f(V: int, xs: list[int]) -> list[int]:\n    ys = [y * V for y in xs if y > V and y < 9]\n    ys.append(len(xs) + V)\n    return ys\n#f(2, [1, 3, 5, 12]) f(0, [])",
    "def f(xs: list[int]) -> int:\n    t = 0\n    for i, V in enumerate(xs):\n        if V < 0 or i > 3:\n            continue\n        t += V * i\n    return t\n#f([4, -1, 5, 6, 9]) f([])",
    "def f(V: int, n: int) -> str:\n    try:\n        return str(10 // n)\n    except ZeroDivisionError:\n        return str(V)\n#f(3, 0) f(3, 5)",
    "def f(V: int, n: int) -> str:\n    try:\n        if n == 0:\n            raise ValueError('zero')\n        return f'{V}!'\n    except ValueError as e:\n        return f'{V}?'\n#f(3, 0) f(3, 5)",
    "def f(n: int) -> str:\n    try:\n        if n == 0:\n            raise ValueError('a')\n        return 'c'\n    except ValueError as V:\n        try:\n            raise ValueError('b')\n        except ValueError:\n            return str(V)\n#f(0) f(1)",
    "V = False\n\ndef f(xs: list[int]) -> int:\n    for z in xs:\n        if z > 2:\n            break\n    else:\n        return 100\n    return 0\n#f([1, 5]) f([1])",
    "def V() -> bool:\n    return False\n\ndef f(xs: list[int]) -> int:\n    for z in xs:\n        if z > 2:\n            break\n    else:\n        return 100\n    return 0\n#f([1, 5]) V()",
    "from typing import Optional\n\nV: Optional[int] = 8\n\ndef f(n: int) -> Optional[int]:\n    return n if n > 3 else None\n#f(2) f(5) V",
    "from typing import Optional\n\ndef V(n: int) -> int:\n    return n + 1\n\ndef f(n: int) -> Optional[int]:\n    if n > 3:\n        return n\n    return None\n#f(2) f(5) V(1)",
    "def f(bs: list[bool]) -> int:\n    if any(not V for V in bs):\n        return 1\n    return 0\n#f([False]) f([True]) f([])",
    "def f(bs: list[int]) -> int:\n    if all(V > 2 for V in bs) or sum(V for V in bs) == 3:\n        return 1\n    return 0\n#f([3]) f([1, 2]) f([1])",
    "def f(n: int) -> int:\n    g = lambda V: V + n\n    return g(3) * len([n, n])\n#f(2) f(-1)",
    "def V(n: int) -> int:\n    return 0\n\ndef f(n: int) -> int:\n    return n + V(n)\n#f(3) V(2)",
    "def g(n: int, V: int = 4) -> int:\n    return n * V\n\ndef f(n: int) -> int:\n    return g(n) + g(n, V=n) + g(V=2, n=1)\n#f(3)",
    "class A:\n    @staticmethod\n    def V() -> bool:\n        return False\n\n    @staticmethod\n    def g(xs: list[int]) -> int:\n        for z in xs:\n            if z > 2:\n                break\n        else:\n            return 100\n        return 0\n\ndef f(n: int) -> int:\n    return A.g([n])\n#f(1) f(5)",
    "class A:\n    def __init__(self, V: int):\n        self.V = V\n\n    def g(self) -> int:\n        return self.V + len([1, 2])\n\ndef f(n: int) -> int:\n    return A(n).g()\n#f(1) f(5)",
    "class V:\n    def __init__(self, k: int):\n        self.k = k\n\ndef f(n: int) -> int:\n    return V(n).k + len([n])\n#f(1) f(5)",
    "def f(xs: list[int]) -> int:\n    t = 0\n    for z in xs:\n        if (V := z * 2) > 4:\n            t += V\n    return t\n#f([1, 5, 3])",
    "def f(n: int) -> int:\n    def V(k: int) -> int:\n        return k + n\n    return V(2) * V(n)\n#f(3)",
]


def filled(program, name):
    source, calls = re.sub(r"\bV\b", name, program).rsplit("\n#", 1)
    calls = re.findall(r"\w+\([^()]*(?:\([^()]*\))?[^()]*\)|\w+", calls)
    return source + '\n\nif __name__ == "__main__":\n' + "".join(f"    print({c})\n" for c in calls)


def in_python(text):
    with contextlib.redirect_stdout(io.StringIO()) as out:
        exec(text, {"__name__": "__main__"})
    return out.getvalue()


#: A program with `T` and `U` for the names, and what becomes of `T`.
SCOPES = """T = 5
U = 7

def f(n: int, T: int = 2) -> int:
    U = n * T
    def g(k: int) -> int:
        nonlocal U
        U += k
        return U
    return g(T) + U

def h() -> int:
    global T
    T += U
    return T + sum(T * U for U in range(3)) + f(T=1, n=T)

print(T, U, f(3), f(3, T=4), h(), T, U, [T for T in (1, 2)], (lambda T: T + U)(1), f"{T}{U}", {"T": U})
del U
try:
    print(U)
except NameError:
    print(T)
"""


def renaming(rand, many):
    """The renamed program does the same, for Python; the new names were chosen by the program too, on purpose."""
    changed = 0
    for _ in range(many):
        t = rand.choice(sorted(TAKEN))
        u = rand.choice([f"v_{t}", f"v_{t}_", rand.choice(sorted(TAKEN - {t}))])
        text = re.sub(r"\bU\b", u, re.sub(r"\bT\b", t, SCOPES))
        tree = ast.parse(text)
        new = rename(tree)
        assert t in new and not {*new.values()} & {*re.findall(r"\w+", text)}, new
        assert in_python(ast.unparse(tree)) == in_python(text), (new, text)
        changed += len(new)
    for text in ("def f(**k):\n    pass\ntrue = 1\nf(true=2)", "true = 1\nprint(globals())", "from other import true", "class A:\n    none = 1", "class A:\n    def pyPrintArg(self):\n        return 50", "class A:\n    def g(self):\n        self.some = 1", "true = 1\nf(**{'true': 2})"):
        try:
            assert not rename(ast.parse(text)), text
        except Taken:
            continue
        raise AssertionError(text)
    return changed


def in_strict(s):
    """What is changed is said, and a function is refused: the certificate names it."""
    source = "def {}(n: int) -> int:\n    {} = n > 3\n    for i in range(n):\n        if i == 2:\n            break\n    else:\n        return 100\n    if {}:\n        return 7\n    return 1\n"
    info, result = s.strict_candidate(source.format("f", "true", "true").encode())
    assert result and info["renamed"] == {"true": "v_true"} and info["trace"]["frontend"], info
    info, result = s.strict_candidate(source.format("f", "a", "a").encode())
    assert result and "renamed" not in info, info
    info, result = s.strict_candidate(source.format("true", "a", "a").encode())
    assert result is None and info["reason"] == "name-capture", info


def compared(done, ends):
    """Runs these emitted programs in one file of Lean; one that Lean refuses is looked for by halves."""
    if not done:
        return
    head, bodies, mains = None, [], []
    for i, (_, _, code) in enumerate(done):
        head, body = code.split("namespace PastaLean.User.Root", 1)
        bodies.append(("namespace PastaLean.User.Root" + body).replace("PastaLean.User.Root", f"PastaLean.User.R{i}"))
        mains.append(f'  IO.println "<{i}>"\n  _root_.PastaLean.User.R{i}.main')
    run = run_program(head + "\n".join(bodies) + "\n_root_.def".replace("_root_.", "") + " main : IO Unit := do\n" + "\n".join(mains) + "\n", timeout=300)
    if not run.ok:
        if len(done) == 1:
            ends["refused by Lean"] += 1
            return
        compared(done[:len(done) // 2], ends)
        compared(done[len(done) // 2:], ends)
        return
    for (name, text, code), said in zip(done, re.split(r"<\d+>\n", run.stdout)[1:], strict=True):
        assert said == in_python(text), (name, text, in_python(text), said, code)
        ends["as Python"] += 1


def main():
    seed, many = map(int, [*sys.argv[1:], *[7, 120][len(sys.argv) - 1:]])
    rand, ends = random.Random(seed), collections.Counter()
    print(f"{renaming(rand, 300)} names changed, the programs do the same")
    with Session(mode="run", best_effort=False) as s:
        in_strict(s)
    cases = [(p, n) for p in PROGRAMS for n in FIRST[:8]] + [(rand.choice(PROGRAMS), rand.choice(NAMES)) for _ in range(many)]
    for mode, heap, cases in (("run", False, cases), ("run", True, cases[::3]), ("prove", False, cases[1::4])):
        done = []
        with Session(mode=mode, best_effort=False, heap=heap) as s:
            for program, name in cases:
                text = filled(program, name)
                result = s.translate(text)
                if result.ok:
                    done.append((name, text, result.lean_code))
                else:
                    ends["refused"] += 1
        for i in range(0, len(done), 16):
            compared(done[i:i + 16], ends)
    assert ends["as Python"] > 150, ends
    print(f"names of Lean in programs: {dict(ends)}")


if __name__ == "__main__":
    main()
