"""What is emitted knows no limit of recursion. Why recursion is refused by the strict rules, also where it plainly ends: CPython raises `RecursionError` at some depth, and what is emitted goes on.
If one of the two changes, this fails, and the refusal has to be looked at again.
Functions that call each other without recursion are accepted: that there is room for their frames is the fact `calls-succeed`, which is supposed."""
import sys

from pastalean import Session
from pastalean.backend.lean import run_program

#: Function, an argument with which both agree, one with which they do not and what the emitted text gives.
PROGRAMS = [("def f(n: int) -> int:\n    if n <= 0:\n        return 0\n    return 1 + f(n - 1)\n", "10", "5000", "5000"),
            ("def f(n: int) -> int:\n    if n <= 0:\n        return 0\n    return 1 + f(n // 2)\n", "5000", "2 ** 1200", "1201")]

CHAIN = """def h(xs: list[int], n: int) -> int:
    xs.append(n)
    return len(xs)

def g(xs: list[int], n: int) -> int:
    return h(xs, n) + 1

def f(xs: list[int], n: int) -> int:
    return g(xs, n) + 1
"""


def chain(session):
    """With room for `f` and for no more, CPython raises before the write."""
    info, _ = session.strict_candidate(CHAIN.encode())
    assert info["rule"] == "calls" and "calls-succeed" in str(info["facts"]), info
    env, ends = {}, []
    exec(CHAIN, env)

    def under(depth, xs):
        return env["f"](xs, 1) if depth == 0 else under(depth - 1, xs)

    for depth in range(1000):
        xs = []
        try:
            ends.append((under(depth, xs), xs))
        except RecursionError:
            ends.append(("RecursionError", xs))
    first = next(i for i, e in enumerate(ends) if e[0] == "RecursionError")
    assert first > 900 and all(e == (3, [1]) for e in ends[:first]) and all(e == ("RecursionError", []) for e in ends[first:])


def python(source, call):
    env = {}
    exec(source, env)
    try:
        return str(eval(call, env))
    except RecursionError:
        return "RecursionError"


def main():
    assert sys.getrecursionlimit() == 1000
    with Session(mode="run", best_effort=False) as session:
        for source, small, large, given in PROGRAMS:
            info, result = session.strict_candidate(source.encode())
            assert result is None and "recursion" in info["detail"], info
            text = source + f'\n\nif __name__ == "__main__":\n    print(f({small}))\n    print(f({large}))\n'
            run = run_program(session.translate(text).lean_code, timeout=120)
            assert run.ok and run.stdout.split() == [python(source, f"f({small})"), given], run
            assert python(source, f"f({large})") == "RecursionError"
        chain(session)
    print(f"recursion: {len(PROGRAMS)} functions that end are refused, and run deeper than CPython; a chain of calls supposes the room")


if __name__ == "__main__":
    main()
