"""What fails in Python, by value: in a `try` it raises, or the program is refused; elsewhere the program stops, with a status
that is not 0. Compared with CPython."""
import contextlib
import io
import sys

from pastalean.backend.lean import run_program
from pastalean import Session

#: name -> (the statements, is it refused in a `try`?)
CASES = {
    "int": ("t = int(s)", False), "int base": ("t = int('0x', 16)", False), "float": ("t = int(float(s))", False),
    "item": ("t = xs[n]", False), "store": ("xs[n] = 1", True), "del item": ("del xs[n]", True),
    "key": ("t = d[n]", False), "del key": ("del d[n]", True), "//": ("t = 1 // (n - n)", False), "%": ("t = 1 % (n - n)", False),
    "/": ("t = int(1 / (n - n))", False), "divmod": ("t = divmod(1, n - n)[0]", False), "**": ("t = 0 ** -n", False),
    "<<": ("t = 1 << -n", False), ">>": ("t = 1 >> -n", False), "pop": ("ys = [1]\nys.pop()\nt = ys.pop()", True),
    "pop at": ("t = xs.pop(n)", True), "pop key": ("t = d.pop(n)", True), "pop set": ("st.pop()\nst.pop()\nt = st.pop()", True),
    "index": ("t = xs.index(n)", False), "text index": ("t = s.index('q')", False), "remove": ("xs.remove(n)", True),
    "remove from set": ("st.remove(n)", True), "max": ("t = max(zs)", False), "min": ("t = min(zs)", False),
    "next": ("t = next(iter(zs))", False), "chr": ("t = len(chr(-n))", False), "ord": ("t = ord(s + s)", False),
    "split": ("t = len(s.split(''))", False), "character": ("t = ord(s[n])", False), "tuple item": ("t = (1, 2, 3)[n]", False),
    "sqrt": ("t = int(math.sqrt(-n))", False), "exp": ("t = int(math.exp(n * n * n))", False), "range": ("t = len(range(0, 3, n - n))", False),
    "unpack": ("a, b = xs", False), "assert": ("assert n < 2", False),
}
#: Outside of a `try` these go on without a word (TODO.md).
SILENT = {"unpack", "assert"}
#: The one that does not fail comes first: the program must be right there.
PROGRAM = """import math

def work(n: int, s: str) -> int:
    xs = [1, 2, 3]
    d = {1: 2}
    zs: list[int] = []
    st = {1, 2}
    t = 7
    %s
    return t + len(xs) + len(d) + len(st) + len(zs)

def direct(n: int, s: str) -> int:
    xs = [1, 2, 3]
    d = {1: 2}
    zs: list[int] = []
    st = {1, 2}
    t = 7
    try:
        %s
    except (ValueError, LookupError, ArithmeticError, TypeError, AssertionError, StopIteration) as e:
        print("caught", t)
        return 100
    return t + len(xs) + len(d) + len(st) + len(zs)

def through(n: int, s: str) -> int:
    try:
        return work(n, s)
    except Exception:
        return 200

if __name__ == "__main__":
    print("start")
    %s
"""


def program(body, main):
    return PROGRAM % (body.replace("\n", "\n    "), body.replace("\n", "\n        "), main)


def alone(source):
    """The same without the functions that have a `try`."""
    return source[:source.index("def direct")] + source[source.index("if __name__"):]


def python(source):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        try:
            exec(source, {"__name__": "__main__"})
        except Exception:
            return out.getvalue(), False
    return out.getvalue(), True


def main():
    names = sys.argv[1:] or list(CASES)
    refused = 0
    with Session(mode="run", best_effort=False) as session:
        for name in names:
            body, no = CASES[name]
            inside = program(body, 'print(direct(9, "x"), through(9, "x"))')
            done = session.translate(inside)
            assert done.ok != no, (name, done.error)
            if no:
                assert "in a `try`" in done.error, (name, done.error)
                refused += 1
            else:
                run = run_program(done.lean_code, timeout=200)
                assert (run.stdout, run.ok) == python(inside), (name, python(inside), run)
            outside = alone(program(body, 'print(work(9, "x"))'))
            assert not python(outside)[1], name
            done = session.translate(outside)
            assert done.ok, (name, done.error)
            run = run_program(done.lean_code, timeout=200)
            assert run.ok == (name in SILENT), (name, run)
            assert name in SILENT or run.returncode == 134 and run.stdout == "start\n", (name, run)
    print(f"what fails, by value, passed: {len(names)} operations, {refused} refused in a `try`")


if __name__ == "__main__":
    main()
