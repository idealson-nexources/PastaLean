"""Tuples that Lean's product does not tell from another: refused where it would show, and right where it does not."""
import contextlib
import io

from pastalean.backend.lean import run_program
from pastalean import Session

HEAD = "def deep(a: int, b: int):\n    return a, (a, b)\n\ndef f(a: int, b: int) -> int:\n    v = (a, b)\n    w = (a, v)\n    vs = [v]\n    d = {a: v}\n"
RIGHT = """def pair(n: int) -> tuple[int, int]:
    return n, n + 1

def f(a: int, b: int) -> int:
    v = (a, b)
    w = (a, v)
    print(v, w[0], w[1], len(v), v == (1, 2), (v, a), f"{v} {a}")
    k, z = w
    x, y = z
    print(k, x, y, (a, b, a), pair(a))
    return x

if __name__ == "__main__":
    print(f(1, 2))
"""
#: Lists of tuples: by value only (TODO.md).
LISTS = """def f(a: int, b: int) -> int:
    v = (a, b)
    rows = [(1, (a, b)), (2, (b, a))]
    for k, (x, y) in rows:
        print(k, x, y)
    for i, p in enumerate([v]):
        print(i, p, f"{p} {i}")
    print(sorted([(b, a), v]), [v, (b, a)])
    return len(rows)

if __name__ == "__main__":
    print(f(1, 2))
"""
REFUSED = ["print(w)", "print(deep(a, b))", "print((a, (b, a)))", "print([w])", "s = str(w)", "s = f'{w}'", "print(w == (a, a, b))", "print(len(w))",
           "print(d.items())", "print(list(enumerate(vs)))", "for t in enumerate(vs):\n        print(t)", "print(list(zip([1], vs)))",
           "raise ValueError(w)", "u = (a,)", "print((a,))", "print([(a,)])", "print(len((vs,)))", "raise ValueError((a,))"]


def main():
    for heap in (False, True):
        with Session(mode="run", heap=heap, best_effort=False) as session:
            for source in [RIGHT] + [LISTS] * (not heap):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    exec(source, {"__name__": "__main__"})
                done = session.translate(source)
                assert done.ok, (heap, done.error)
                run = run_program(done.lean_code, timeout=100)
                assert run.ok and run.stdout == out.getvalue(), (heap, out.getvalue(), run)
            for line in REFUSED:
                try:
                    done = session.translate(f"{HEAD}    {line}\n    return 1\n")
                    why = "" if done.ok else str(done.error)
                except NotImplementedError as e:
                    why = str(e)
                assert "tuple" in why, (heap, line, why)
    print(f"shapes of tuples passed: {len(REFUSED)} refused")


if __name__ == "__main__":
    main()
