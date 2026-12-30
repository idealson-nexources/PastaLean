"""An object held by reference is never shown, compared or found by its address (`--heap`).

Each program runs in CPython first. The translation prints the same, or there is none: it is refused, or Lean rejects it.
`AGREE`: the first is asked for.
"""
import contextlib
import io
import re
import textwrap
from concurrent.futures import ThreadPoolExecutor

from pastalean.api import Session
from pastalean.backend.lean import run_program

HEAD = '''
class P:
    def __init__(self, n: int) -> None:
        self.n = n
        self.xs = [n]

def make(n: int) -> list[int]:
    return [n, n + 1]

def pair(n: int) -> tuple[list[int], list[int]]:
    a = [n]
    b = [n, 2]
    return a, b

'''
SHOW = '''def show(rows: list[list[int]]) -> None:
    for r in rows:
        print(r)

'''
AGREE = [
    "a = P(1)\nb = P(1)\nc = a\nprint(a == b, a == c, a is b, a is c, a != b, a is not c)",
    "a = P(1)\nb = P(1)\nprint(a.xs, a.xs == b.xs, a.xs is b.xs, a.xs is a.xs)",
    "a = [1]\nb = a\nc = [1]\nprint(a is b, a is c, a is not c, a == c, a != c)",
    "a = [1]\nrows = [a, [1]]\nprint(rows[0] is a, rows[1] is a, rows[1] == a, rows[0])",
    "a, b = pair(4)\nprint(a)\nb.append(1)\nprint(a, b)",
    "print(make(3), str(make(3)))\nxs = make(4)\nprint(xs)",
    "a = 3\nb = 3\nprint(a is b, a is not None)",
]
#: What was shown as `{ addr := 0 }`, or compared by address, and what is near it.
OTHERS = [
    *(f"for xs in ([1], [3, 2]):\n    print({shown})" for shown in (
        "xs", "str(xs)", "repr(xs)", 'f"{xs}"', '"{}".format(xs)', "xs, xs, sep='-'", "xs == [1]", "len(xs), 3 in xs")),
    "a = [1]\nb = [1]\nfor xs in (a, b):\n    print(xs == a, xs is a)",
    "for n, xs in ((1, [1]), (2, [5, 6])):\n    print(n, xs)",
    "a = [1]\nprint(a in ([1], [2]), [2] in ([1], [2]))",
    "t = pair(4)\nprint(t)\nprint(t[0])",
    "t = ([1], [2])\nprint(t == ([1], [2]), t[0] == [1])",
    "rows = [[1], [3, 2]]\nfor xs in rows:\n    print(xs)",
    "rows = [[1], [2, 3]]\nprint(rows)\nrows.pop()\nprint(rows)",
    "rows = [[1], [2]]\nshow(rows)",
    "rows = [[1], [2]]\nprint([1] in rows, rows.count([1]))",
    "a = [1]\nb = [2]\nprint(a if len(a) > 1 else b)",
    "d = {1: [1], 2: [2, 3]}\nfor k in d:\n    print(d[k])\nprint(d)",
    "ps = [(1, [1]), (2, [2])]\nprint(ps)\nfor n, xs in ps:\n    print(xs)",
    "for d in ({1: 2}, {3: 4}):\n    print(d)",
]


def main():
    jobs = []
    with Session(mode="run", heap=True, best_effort=False) as session:
        for body in AGREE + OTHERS:
            source = HEAD + SHOW * ("show(" in body) + "def go() -> None:\n" + textwrap.indent(body, "    ") + "\n\nif __name__ == \"__main__\":\n    go()\n"
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                exec(source, {"__name__": "__main__"})
            jobs.append((body, out.getvalue(), session.translate(source)))

    def end(job):
        body, wanted, result = job
        if not result.ok or result.degraded:
            return "refused"
        run = run_program(result.lean_code, timeout=100)
        if run.ok and run.stdout == wanted:
            return "agrees"
        return "refused" if not run.ok and re.match(r"\S+\.lean:\d+:\d+: error", run.stdout) else f"{body!r}: expected {wanted!r}, got {run}"
    with ThreadPoolExecutor(3) as pool:
        ends = list(pool.map(end, jobs))
    wrong = [e for e in ends if e not in ("agrees", "refused")] + [b for b, e in zip(AGREE, ends) if e == "refused"]
    if wrong:
        raise SystemExit("\n".join(wrong))
    print(f"objects held by reference: {ends.count('agrees')} programs as in Python, {ends.count('refused')} refused, none by address")


if __name__ == "__main__":
    main()
