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


CLASS = '''class Box:
    def __init__(self, v: int):
        self.v = v

    def add(self, n: int) -> int:
        if n < 2:
            raise ValueError(n)
        return n

    def bump(self) -> None:
        self.v = self.v + 5

'''
OPERATOR = CLASS + '''    def __add__(self, n: int) -> int:
        if n < 2:
            raise ValueError(n)
        return n

'''
SHAPE = "x = 1\ntry:\n    x = 5\n    {}\nexcept ValueError:\n    pass\nreturn x"
#: Found by a reader who attacked the analysis: (what stands before, the body). Each was a wrong output.
ATTACKS = [
    # `finally` reads the locals of before the `try`, also without an exception
    ("", "x = 1\ntry:\n    x = 5\nfinally:\n    print(x)\nreturn x"),
    ("", "x = 1\ntry:\n    x = low(n + 2)\nfinally:\n    print(x)\nreturn x"),
    ("", "x = 1\ntry:\n    x = 5\n    return x\nfinally:\n    print(x)"),
    ("", "x = 1\nfor i in range(3):\n    try:\n        x = 5 + i\n        break\n    finally:\n        print(x)\nreturn x"),
    ("", "x = 1\ntry:\n    low(n)\nexcept ValueError:\n    x = 5\nfinally:\n    print(x)\nreturn x"),
    ("", "x = 1\ntry:\n    low(n)\nexcept ValueError:\n    print(0)\nelse:\n    x = low(n) + 5\nfinally:\n    print(x)\nreturn x"),
    # what is bound later, unless a jump skips it
    ("", "x = 1\nfor i in range(3):\n    try:\n        x = 5\n        low(i)\n    except ValueError:\n        pass\n    if i == 0:\n        break\n    x = 0\nreturn x"),
    ("", "x = 1\nfor i in range(n):\n    try:\n        x = 5\n        low(i)\n    except ValueError:\n        continue\n    x = 0\nreturn x"),
    ("", "x = 1\nfor i in range(n + 1):\n    try:\n        x = 5\n        low(i)\n    except ValueError:\n        if i == n:\n            break\n        x = 7\nreturn x"),
    # a change and an exception in one statement
    ("", "x = 1\ntry:\n    y = (x := 5) + low(n)\nexcept ValueError:\n    pass\nreturn x"),
    ("", "x = 1\ntry:\n    if (x := 5) > low(n):\n        print(x)\nexcept ValueError:\n    pass\nreturn x"),
    ("", "x = 1\nxs = [1, 2, 3]\ntry:\n    x, xs[n + 1] = 5, 1\nexcept IndexError:\n    pass\nreturn x"),
    ("", "x = 1\nxs = [1, 2, 3]\ntry:\n    x = xs[n + 1] = 5\nexcept IndexError:\n    pass\nreturn x"),
    ("", "xs = [1, 2, 3]\ntry:\n    y = xs.pop() + low(n)\nexcept ValueError:\n    pass\nreturn len(xs)"),
    ("", "xs = [1]\ntry:\n    ys = [low(xs.pop()) for i in range(1)]\nexcept ValueError:\n    pass\nreturn len(xs)"),
    # `match`
    ("", "x = 1\ntry:\n    match n:\n        case 0:\n            x = 5\n            low(n)\n        case _:\n            x = 6\n            low(n)\nexcept ValueError:\n    pass\nreturn x"),
    ("", "x = 1\nmatch n:\n    case 0:\n        try:\n            x = 5\n            low(n)\n        except ValueError:\n            pass\n    case _:\n        x = 6\nreturn x"),
    # what was said not to raise
    ("", "xs = [1] * n\n" + SHAPE.format("a, b = xs")),
    ("", SHAPE.format("ys = list(range(0, 3, n))")),
    ("", SHAPE.format("y = 'ab'.split('' * n)")),
    (CLASS, "c = Box(1)\n" + SHAPE.format("c.add(n)")),
    (OPERATOR, "c = Box(1)\n" + SHAPE.format("y = c + n")),
    ("", "xs = [1] * n\nx = 1\ntry:\n    x = 2\nexcept ValueError:\n    x = 50\nelse:\n    a, b = xs\nreturn x"),
    (CLASS, "c = Box(1)\nx = 1\ntry:\n    x = 2\nexcept ValueError:\n    x = 50\nelse:\n    x = c.add(n)\nreturn x"),
    # a change by a function made inside, by a method, by a function of a library under another name
    ("", "xs = [1]\ndef g(v: int) -> None:\n    xs.append(v)\ntry:\n    g(n)\n    low(n)\nexcept ValueError:\n    pass\nreturn len(xs)"),
    ("", "xs = [1]\ndef g(ys: list[int], v: int) -> None:\n    ys.append(v)\ntry:\n    g(xs, n)\n    low(n)\nexcept ValueError:\n    pass\nreturn len(xs)"),
    ("", "x = 1\ndef g() -> None:\n    nonlocal x\n    x = 5\ntry:\n    g()\n    low(n)\nexcept ValueError:\n    pass\nreturn x"),
    ("", "xs = [1]\ndef g(v: int) -> None:\n    try:\n        xs.append(v)\n        low(v)\n    except ValueError:\n        pass\ng(n)\nreturn len(xs)"),
    # the second reading: a function made inside that reads, `extend` that stops half-way, a name that the `try` alone binds
    ("", "x = 1\ndef show() -> None:\n    print(x)\ntry:\n    x = 5\nfinally:\n    show()\nreturn 2"),
    ("", "x = 1\ndef show() -> None:\n    print(x)\ntry:\n    x = 5\n    low(n)\nexcept ValueError:\n    show()\n    return 0\nreturn 2"),
    ("", "x = 1\nshow = lambda: x\ntry:\n    x = 5\n    low(n)\nexcept ValueError:\n    return show()\nreturn 2"),
    ("", "zs = [1, 2]\nxs = [1]\ntry:\n    xs.extend(zs[i] for i in range(3))\nexcept IndexError:\n    pass\nreturn len(xs)"),
    ("", "try:\n    x = low(n)\nexcept ValueError:\n    pass\nreturn x"),
    (CLASS, "c = Box(1)\ntry:\n    c.bump()\n    low(n)\nexcept ValueError:\n    pass\nreturn c.v"),
    ("from heapq import heappush as hp\n\n", "xs = [3, 4]\ntry:\n    hp(xs, 1)\n    low(n)\nexcept ValueError:\n    pass\nreturn xs[0] + len(xs)"),
]


#: Usual programs, which must be taken.
HARMLESS = [
    "for s in ['1', 'x']:\n    try:\n        k = s.strip()\n        print(k, low(len(k) + n))\n    except ValueError:\n        print('bad', s)\nreturn 1",
    "for i in range(n + 2):\n    try:\n        y = low(i)\n        z = low(y)\n        print(y + z)\n    except ValueError:\n        continue\nreturn 1",
    "t = 1\nmsg = 'a'\ntry:\n    t = 2\n    print(msg.ljust(5), t)\n    t = low(n)\nexcept ValueError:\n    print('low')\nreturn 1",
]


def attacks(session, heap):
    """Refused, by the analysis or by Lean, or right."""
    right = 0
    for before, body in ATTACKS + [("", b) for b in HARMLESS]:
        # By value these four do not raise, with or without a `try` (TODO.md).
        if not heap and any(w in body for w in ("a, b = xs", "xs[n + 1]", "range(0, 3, n)", ".split(")):
            continue
        source = before + program([body])
        done = session.translate(source)
        assert done.ok or body not in HARMLESS, (heap, body, done.error)
        if not done.ok:
            continue
        run = run_program(done.lean_code, timeout=100)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            try:
                exec(source, {"__name__": "__main__"})
            except UnboundLocalError:
                raise AssertionError(source) from None
        # What Lean does not compile prints its fault, and nothing of the program.
        assert run.stdout == out.getvalue() or ": error" in run.stdout, (heap, before, body, out.getvalue(), run)
        right += run.stdout == out.getvalue()
    return right


def main():
    right = []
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
            right.append(attacks(session, heap))
            for body in (body for body, modes in CASES if heap not in modes):
                done = session.translate(program([body]))
                why = str(done.error)
                if done.ok:
                    assert "put(" in body and not run_program(done.lean_code, timeout=100).ok, (heap, body, done.lean_code)
                else:
                    assert "would undo" in why, (heap, body, why)
    print(f"what a `try` leaves behind passed: {len(CASES)} functions, {len(ATTACKS)} attacks (right by value and with a heap: {right})")


if __name__ == "__main__":
    main()
