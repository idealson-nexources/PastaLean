"""What a `try` leaves behind: the locals that its body changed before an exception, and the exceptions of its `else`.
As in CPython, or refused: by value and under `--heap`."""
import contextlib
import io

from pastalean.api import Session
from pastalean.backend.lean import run_program

LOW = '''def low(n: int) -> int:
    if n < 2:
        raise ValueError(n)
    return n

'''
PUT = '''def put(xs: list[int], v: int) -> int:
    xs.append(v)
    if v == 0:
        raise ValueError("zero")
    return len(xs)

'''


def program(bodies):
    text = LOW * any("low(" in b for b in bodies) + PUT * any("put(" in b for b in bodies)
    for i, body in enumerate(bodies):
        text += f"def f{i}(n: int) -> int:\n" + "".join(f"    {line}\n" for line in body.split("\n")) + "\n"
    text += 'if __name__ == "__main__":\n    for k in range(4):\n'
    for i in range(len(bodies)):
        text += f"        try:\n            print({i}, f{i}(k))\n        except ValueError as e:\n            print({i}, 'out', e)\n"
    return text


HEAP, BOTH, NONE = {True}, {False, True}, set()

# body of `f`, the modes that take it
CASES = [
    # the change comes last, or nobody reads it, or the handler binds the name first, or leaves
    ("x = 1\ntry:\n    x = low(n)\nexcept ValueError:\n    pass\nreturn x", BOTH),
    ("x = 1\ntry:\n    x = 5\n    low(n)\nexcept ValueError:\n    x = 7\nreturn x", BOTH),
    ("x = 1\ntry:\n    x = 5\n    low(n)\nexcept ValueError:\n    return -1\nreturn x", BOTH),
    ("x = 1\ntry:\n    x = 5\n    y = x + 1\nexcept ValueError:\n    pass\nreturn x + y", BOTH),
    ("x = 1\nfor i in range(4):\n    try:\n        v = low(i)\n        x += v\n    except ValueError:\n        continue\nreturn x", BOTH),
    # a `try` that ends another one: each way out of the inner one, or none
    ("k = 1\nk = k + n\ntry:\n    try:\n        return low(n) + k\n    except KeyError:\n        return 7\nexcept ValueError:\n    return -k", BOTH),
    ("k = 1\nk = k + n\ntry:\n    try:\n        k = low(n) + k\n    except KeyError:\n        k = 7\nexcept ValueError:\n    return -1\nreturn k", BOTH),
    ("k = 1\nk = k + n\ntry:\n    if k > 3:\n        try:\n            return low(n - 2)\n        except ValueError:\n            return 9\n    else:\n        low(n)\n"
     "except ValueError:\n    return -k\nreturn k", BOTH),
    ("try:\n    try:\n        return low(n)\n    except KeyError:\n        return 7\nexcept ValueError:\n    return -1", BOTH),
    ("try:\n    try:\n        m = low(n)\n        raise ValueError(m)\n    except KeyError:\n        raise IndexError(1)\nexcept ValueError as e:\n    print(e)\nreturn n", BOTH),
    # it would be seen
    ("x = 1\ntry:\n    x = 5\n    low(n)\nexcept ValueError:\n    pass\nreturn x", NONE),
    ("x = 1\ntry:\n    x = 5\n    low(n)\nexcept ValueError:\n    return x\nreturn 0", NONE),
    ("x = 1\ntry:\n    x += 5\n    low(n)\nfinally:\n    print(x)\nreturn x", NONE),
    ("x = 1\ntry:\n    for i in range(3):\n        x += low(2 - i)\nexcept ValueError:\n    print(x)\nreturn x", NONE),
    ("x = 0\nfor i in range(4):\n    try:\n        x += 1\n        low(i)\n    except ValueError:\n        continue\nreturn x", NONE),
    ("x = 1\ntry:\n    try:\n        x = 5\n        low(n)\n    except KeyError:\n        x = 3\nexcept ValueError:\n    pass\nreturn x", NONE),
    # a list lives in the heap, or in the local
    ("xs = [1]\ntry:\n    xs.append(2)\n    if n < 2:\n        raise ValueError(n)\nexcept ValueError:\n    print(xs)\nreturn len(xs)", HEAP),
    ("xs = [1]\ntry:\n    print(put(xs, n))\nexcept ValueError:\n    print(xs)\nreturn len(xs)", HEAP),
    ("xs = [1]\ntry:\n    print(put(xs, n))\nexcept ValueError:\n    return -1\nreturn len(xs)", HEAP),  # by value, no function that writes in its list may raise
    # `else`
    ("try:\n    x = low(n)\nexcept ValueError:\n    print('body')\n    return -1\nelse:\n    print('else', low(x - 1))\nreturn x", BOTH),
    ("try:\n    low(n)\nexcept ValueError:\n    print('body')\nelse:\n    print('else', low(n - 1))\nreturn n", BOTH),
    ("try:\n    low(n)\nexcept ValueError:\n    print('body')\nelse:\n    print('else', low(n - 1))\nfinally:\n    print('final')\nreturn n", BOTH),
    ("try:\n    low(n)\nexcept ValueError:\n    return -1\nelse:\n    return low(n - 1)", BOTH),
    ("try:\n    low(n)\nexcept ValueError:\n    return -1\nelse:\n    print('fine')\nfinally:\n    print('final')\nreturn n", BOTH),
]


def main():
    for heap in (False, True):
        with Session(mode="run", heap=heap, best_effort=False) as session:
            taken = [body for body, modes in CASES if heap in modes]
            for bodies in filter(None, ([b for b in taken if "xs" not in b], [b for b in taken if "xs" in b])):
                source = program(bodies)
                done = session.translate(source)
                assert done.ok, (heap, done.error)
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    exec(source, {"__name__": "__main__"})
                run = run_program(done.lean_code, timeout=100)
                assert run.ok and run.stdout == out.getvalue(), (heap, out.getvalue(), run)
            for body in (body for body, modes in CASES if heap not in modes):
                done = session.translate(program([body]))
                why = str(done.error)
                if done.ok:
                    assert "put(" in body and not run_program(done.lean_code, timeout=100).ok, (heap, body, done.lean_code)
                else:
                    assert "would undo" in why, (heap, body, why)
    print(f"what a `try` leaves behind passed: {len(CASES)} functions")


if __name__ == "__main__":
    main()
