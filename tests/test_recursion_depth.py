"""Why recursion is refused by the strict rules, also where it plainly ends: CPython raises `RecursionError` at some depth, and what is emitted goes on.
If one of the two changes, this fails, and the refusal has to be looked at again."""
import sys

from pastalean import Session
from pastalean.backend.lean import run_program

#: Function, an argument with which both agree, one with which they do not and what the emitted text gives.
PROGRAMS = [("def f(n: int) -> int:\n    if n <= 0:\n        return 0\n    return 1 + f(n - 1)\n", "10", "5000", "5000"),
            ("def f(n: int) -> int:\n    if n <= 0:\n        return 0\n    return 1 + f(n // 2)\n", "5000", "2 ** 1200", "1201")]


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
    print(f"recursion: {len(PROGRAMS)} functions that end are refused, and run deeper than CPython")


if __name__ == "__main__":
    main()
