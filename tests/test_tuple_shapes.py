"""Tuples that Lean's product does not tell from another: refused where it would show, and right where it does not."""
import contextlib
import io

from pastalean.backend.lean import run_program
from pastalean import Session

HEAD = "from itertools import combinations, permutations, product\n\ndef deep(a: int, b: int):\n    return a, (a, b)\n\ndef f(a: int, b: int) -> int:\n    v = (a, b)\n    w = (a, v)\n    vs = [v]\n    d = {a: v}\n"
RIGHT = """def pair(n: int) -> tuple[int, int]:
    return n, n + 1

def f(a: int, b: int) -> int:
    v = (a, b)
    w = (a, v)
    print(v, w[0], w[1], len(v), v == (1, 2), (v, a), f"{v} {a}")
    k, z = w
    x, y = z
    print(k, x, y, (a, b, a), pair(a))
    t = tuple([a, b])
    print(len(t), t[0], sum(t))
    p, *q, r = [a, b, a, b]
    return x + p + len(q) + r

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
    p, *q, r = [a, b, a, b]
    return len(rows) + p + len(q) + r

if __name__ == "__main__":
    print(f(1, 2))
"""
REFUSED = ["print(w)", "print(deep(a, b))", "print((a, (b, a)))", "print([w])", "s = str(w)", "s = f'{w}'", "print(w == (a, a, b))", "print(len(w))",
           "print(d.items())", "print(list(enumerate(vs)))", "for t in enumerate(vs):\n        print(t)", "print(list(zip([1], vs)))",
           "print(*[w])", "print([t for t in [w]])", "print([(i, (i, i)) for i in range(b)])", "print([(i, p) for i, p in enumerate(vs)])",
           "print([w] + [w])", "print([w] * 2)", "print('{}'.format(w))", "print(', '.join(map(str, [w])))", "print(list(map(len, [w])))",
           "print((a, divmod(7, 2)))", "u = divmod(7, 2)\n    print((a, u))", "print((a, 'a-b'.partition('-')))",
           "print(v + (1, 2))", "print(len(v + v))", "print(v * 2)", "print(w[-1])", "for x in w:\n        print(x)", "print((*v, a))",
           "print({k: (k, (k, k)) for k in [1]})", "print({(a,): 1})",
           "print(tuple([1, 2]))", "t = tuple([a, b])\n    print(t)", "print(f'{tuple([a])}')", "print(list(combinations([1, 2, 3], 2)))",
           "for c in permutations([1, 2]):\n        print(c)", "print([p for p in product([1], [2])])", "print(())",
           "raise ValueError(w)", "u = (a,)", "print((a,))", "print([(a,)])", "print(len((vs,)))", "raise ValueError((a,))"]


#: By value a method is a pure function: what it prints was lost.
METHOD = '''class C:
    def __init__(self) -> None:
        self.v = 1

    def close(self) -> int:
        print("close")
        return self.v


def f(n: int) -> int:
    c = C()
    c.close()
    return 1
'''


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
            if not heap:
                done = session.translate(METHOD)
                assert not done.ok and "prints or reads" in str(done.error), done
            for line in REFUSED:
                done = session.translate(f"{HEAD}    {line}\n    return 1\n")
                why = "" if done.ok else str(done.error)
                assert "tuple" in why or "Starred" in why, (heap, line, why)
    print(f"shapes of tuples passed: {len(REFUSED)} refused")


if __name__ == "__main__":
    main()
