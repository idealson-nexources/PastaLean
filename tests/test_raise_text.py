"""What `raise` raises: its class, `str(e)` and `repr(e)`, what its arguments and its cause do, a `raise` alone or of a caught exception.
As in CPython, by value and under `--heap`, or refused."""
import contextlib
import io

from pastalean.api import Session
from pastalean.backend.lean import run_program

SOURCE = '''def f(n: int, w: str) -> int:
    if n == 0:
        raise ValueError(n > 5)
    if n == 1:
        raise KeyError(w)
    if n == 2:
        raise ValueError(w)
    if n == 3:
        raise ValueError(f"{w}!")
    if n == 4:
        raise KeyError("k")
    if n == 5:
        raise ValueError(w, n, n > 2)
    if n == 6:
        raise KeyError(w, n)
    if n == 7:
        raise RuntimeError()
    if n == 8:
        raise KeyError(n)
    if n == 9:
        raise ValueError("high", n, 7 // (n - DOWN))
    return n

if __name__ == "__main__":
    for k in range(11):
        try:
            print(f(k, "it's"))
        except (ValueError, RuntimeError) as e:
            print("V", e)
        except KeyError as e:
            print("K", e)
        except ZeroDivisionError as e:
            print("Z", e)
'''

AGAIN = '''def alone(n: int) -> int:
    try:
        if n == 0:
            raise ValueError("a", n)
        if n == 1:
            raise KeyError(f"k{n}")
        if n == 2:
            raise ValueError
    except (ValueError, KeyError):
        try:
            print("inner", n)
        except ValueError:
            raise
        raise
    return n

def named(n: int) -> int:
    try:
        if n < 2:
            raise ValueError(n)
        if n == 2:
            raise IndexError()
    except ValueError as e:
        raise e
    except IndexError as e:
        raise RuntimeError("late", n) from e
    return n

def caused(n: int) -> int:
    if n == 0:
        raise ValueError("a") from None
    if n == 1:
        raise ValueError("b", (n, "c")) from KeyError(n)
    return n

if __name__ == "__main__":
    for k in range(4):
        for f in ("alone", "named", "caused"):
            try:
                if f == "alone":
                    print(alone(k))
                elif f == "named":
                    print(named(k))
                else:
                    print(caused(k))
            except ValueError as e:
                print("V", e, repr(e), f"<{e}>", str(e))
            except KeyError as e:
                print("K", e, repr(e), f"<{e}>", str(e))
            except RuntimeError as e:
                print("R", e, repr(e), f"<{e}>", str(e))
'''

CATCH = '''if __name__ == "__main__":
    try:
        f()
    except Exception:
        print("caught")
'''

OUTSIDE = '''def f(n: int) -> int:
    try:
        if n == 0:
            raise SystemExit(3)
        if n == 1:
            raise KeyboardInterrupt
        if n == 2:
            raise KeyError(n)
    except (IndexError, Exception) as e:
        print("inner", e)
    return n

if __name__ == "__main__":
    for k in range(4):
        try:
            try:
                print(f(k))
            except Exception as e:
                print("wrong", e)
        except SystemExit as e:
            print("exit", e)
        except BaseException as e:
            print("base", e)
'''

# `str` of an `OSError` with two arguments is no tuple.
REFUSED = ["raise OSError(2, 'no')", "raise ValueError(*[1, 2])", "raise ValueError('a', x=1)", "raise", "raise 5", "raise ValueError('a') from 5",
           "try:\n        pass\n    finally:\n        raise"]


def main():
    # An argument that fails: only under `--heap`, where the operations raise.
    failing = SOURCE.replace("DOWN", "9")
    for heap, sources in ((False, [SOURCE.replace("DOWN", "3"), AGAIN, OUTSIDE]), (True, [SOURCE.replace("DOWN", "3"), AGAIN, OUTSIDE, failing])):
        with Session(mode="run", heap=heap, best_effort=False) as session:
            for source in sources:
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    exec(source, {"__name__": "__main__"})
                run = run_program(session.translate(source).lean_code, timeout=100)
                assert run.ok and run.stdout == out.getvalue(), (heap, out.getvalue(), run)
            for statement in REFUSED:
                done = session.translate(f"def f() -> None:\n    {statement}\n\n" + CATCH)
                run = done.ok and run_program(done.lean_code, timeout=100)
                assert not run or not run.ok and "caught" not in run.stdout, (heap, statement, run)
    print("what is raised passed")


if __name__ == "__main__":
    main()
