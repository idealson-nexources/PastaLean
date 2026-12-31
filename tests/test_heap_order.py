"""An argument may write to the list that a method or an assignment is about to change (`--heap`).

Each program runs in CPython first; the translation must print the same, or be refused with a reason.
"""
import contextlib
import io
import json

from pastalean.api import Session
from pastalean.backend.lean import run_program
from pastalean.transpile import driver

HEAD = '''
def mutate(a: list[int]) -> int:
    a.append(7)
    return 9

def replace(rows: list[list[int]]) -> int:
    rows[0].append(7)
    rows[0] = [8]
    return 9

def fail(a: list[int], x: int) -> int:
    a.append(7)
    if x == 0:
        raise ValueError("after write")
    return 9
'''

CASES = {
    # the content of the receiver is read after the argument has written to it
    "write": '''
def test(rows: list[list[int]]) -> int:
    rows[0].append(mutate(rows[0]))
    return len(rows[0])

if __name__ == "__main__":
    a = [1]
    print(test([a]))
    print(a)
''',
    # a plain name as the receiver
    "name": '''
def test(a: list[int]) -> int:
    a.append(mutate(a))
    return len(a)

if __name__ == "__main__":
    a = [1]
    print(test(a))
    print(a)
''',
    # the receiver is the object that the slot held before the argument changed the slot
    "replace": '''
def test(rows: list[list[int]]) -> int:
    rows[0].append(replace(rows))
    return len(rows[0])

if __name__ == "__main__":
    a = [1]
    rows = [a]
    print(test(rows))
    print(a)
    print(rows[0])
''',
    # an assignment evaluates its value first, then the list and the index
    "store": '''
def test(rows: list[list[int]]) -> int:
    rows[0][1] = mutate(rows[0])
    return len(rows[0])

if __name__ == "__main__":
    a = [1]
    print(test([a]))
    print(a)
''',
    # a parameter changed or given again in a branch is the list of the caller until then
    "branch": '''
def test(a: list[int], n: int) -> int:
    if n > len(a):
        a.append(n)
    else:
        a = [n]
    a.append(0)
    return len(a)

if __name__ == "__main__":
    a = [1]
    print(test(a, 1))
    print(a)
    print(test(a, 5))
    print(a)
''',
    # a list made in the function has its own cell
    "local": '''
def test(a: list[int], n: int) -> int:
    tmp = [n]
    if n > 0:
        tmp.append(n)
        a.append(len(tmp))
    return len(tmp) + tmp[0]

if __name__ == "__main__":
    a = [1]
    print(test(a, 5))
    print(a)
''',
    # the variables of the program do not meet the names of the translation
    "names": '''
def test(rows: list[list[int]], target: list[int]) -> int:
    rows[0].append(mutate(target))
    return len(rows[0])

if __name__ == "__main__":
    a = [1]
    b = [2]
    print(test([a], b))
    print(a)
    print(b)
''',
    # the keys of a dict come in the order of their first insertion; a key taken out comes back last
    "keys": '''
def test(d: dict[str, int]) -> str:
    d["a"] = 9
    del d["b"]
    d["b"] = 4
    d["0"] = 5
    out = ""
    for k in d:
        out = out + k
    return out

if __name__ == "__main__":
    print(test({"z": 1, "b": 2, "a": 3}))
''',
    # any expression that makes a list makes an object with two names
    "fresh": '''
def test(a: list[int]) -> int:
    b = a[1:]
    c = b
    c.append(1)
    d = [0] * 2
    e = d
    e[0] = 7
    return len(b) * 100 + len(a) * 10 + d[0]

if __name__ == "__main__":
    print(test([1, 2]))
''',
    # a loop reads the list at each turn
    "live": '''
def test(a: list[int], b: list[int]) -> int:
    k = 0
    for x in a:
        if len(b) < 4:
            b.append(x + 1)
        k = k * 2 + x
    for i, x in enumerate(a, 1):
        if i < len(a):
            a[i] = i
        k = k * 2 + x
    for x in reversed(a):
        a[0] = 9
        k = k * 2 + x
    for x, y in zip(a, b):
        b[1] = 9
        k = k * 2 + x * y
    return k

if __name__ == "__main__":
    a = [1, 2]
    print(test(a, a))
    print(test([1, 2], [3, 4]))
''',
    # what a loop goes over: its arguments from left to right, before the first turn
    "source": '''
def test(a: list[int]) -> int:
    k = 0
    for i in range(a.pop(), a.pop(0)):
        k = k * 3 + i
    for i in range(a[0], a.pop(), a.pop()):
        k = k * 3 + i
    for i, x in enumerate(a, start=a.pop()):
        k = k * 3 + i * x
        if len(a) < 5:
            a.append(i)
    for i, x in enumerate(a, a.pop(0)):
        k = k * 3 + i * x
    return k

def stop(a: list[int], n: int) -> None:
    for i in range(n):
        if i == 2:
            return
        a.append(i)
    a.append(9)

if __name__ == "__main__":
    a = [6, 1, 2, 3, 4, 2, 9, 2]
    print(test(a))
    stop(a, 1)
    stop(a, 3)
    print(a)
''',
    # `pop` runs where it is written: what is on its left was read before
    "pop": '''
def pair(x: int, y: int) -> int:
    return x * 10 + y

def test(a: list[int]) -> int:
    k = a[0] + a.pop(0)
    k = k * 10 + len(a) * a.pop()
    a[0] += a.pop(0)
    a.append(5)
    a[a.pop() % 1] = a.pop()
    return pair(k, pair(a[0], a.pop(0)))

if __name__ == "__main__":
    print(test([1, 2, 3, 4, 6, 7]))
    b = [3, 1, 4, 1, 5]
    print(test(b))
    print(b)
''',
    # the target of an augmented assignment is evaluated once, and first
    "target": '''
def test(rows: list[list[int]]) -> int:
    old = rows[0]
    rows[0][0] += replace(rows)
    old[mutate(old) - 9] += mutate(old)
    rows[0][-1] -= len(old)
    return old[0]

if __name__ == "__main__":
    rows = [[1]]
    print(test(rows))
    print(rows[0])
''',
    "pop choice": '''
def test(a: list[int]) -> int:
    k = a[0] + (a.pop() if len(a) > 2 else a[0])
    while a.pop() > 1 and len(a) > 1:
        k += 1
    if a[0] > 0 and a.pop() > 0:
        k += 100
    return k

if __name__ == "__main__":
    a = [1, 2, 3, 4]
    print(test(a))
    print(a)
''',
}

# An item that is not there raises the exception of Python: nothing changes, nothing after it runs.
MISSING = {
    "get": ("a: list[int], k: int", "return a[k]", "[1, 2], 2", "IndexError: list index out of range"),
    "get below": ("a: list[int], k: int", "return a[k]", "[1, 2], -3", "IndexError: list index out of range"),
    "set": ("a: list[int], k: int", "a[k] = 5\n    return a[0]", "[1, 2], 2",
            "IndexError: list assignment index out of range"),
    "pop": ("a: list[int], k: int", "a.pop(k)\n    return a[0]", "[1, 2], 2", "IndexError: pop index out of range"),
    "pop far": ("a: list[int], k: int", "a.pop(k)\n    return a[0]", "[1, 2], -2 ** 63 - 1",
                "OverflowError: Python int too large to convert to C ssize_t"),
    "pop empty": ("a: list[int]", "return a.pop()", "[]", "IndexError: pop from empty list"),
    "del": ("a: list[int], k: int", "del a[k]\n    return a[0]", "[1, 2], 2",
            "IndexError: list assignment index out of range"),
    "search": ("a: list[int], k: int", "i = 0\n    while a[i] != k:\n        i += 1\n    return i", "[1, 2], 5",
               "IndexError: list index out of range"),
    "key": ("d: dict[str, int], k: str", "return d[k]", "{'a': 1}, 'b'", "KeyError: 'b'"),
    "size": ("d: dict[str, int], k: str", "for x in d:\n        d[x + k] = 1\n    return len(d)", "{'a': 1}, 'b'",
             "RuntimeError: dictionary changed size during iteration"),
}

# The argument writes, then raises: the first write stays, and the outer append does not happen.
RAISES = '''
def test(rows: list[list[int]], x: int) -> int:
    rows[0].append(fail(rows[0], x))
    return len(rows[0])
'''
OBSERVE = '''
def main : IO Unit := do
  for x in [(0 : Int), 1] do
    let setup : PastaLean.HeapM PastaLean.User.Root.Val _ := do
      let a ← PastaLean.alloc [(1 : Int)]
      return (a, ← PastaLean.alloc [a])
    match PastaLean.run setup with
    | (.ok (a, rows), heap) =>
      let (out, heap) := PastaLean.runFrom (PastaLean.User.Root.test rows x) heap
      let out := match out with | .ok n => s!"{n}" | .error e => s!"{e.report}"
      match PastaLean.runFrom (PastaLean.readRef a) heap with
      | (.ok content, _) => IO.println s!"{out} {content}"
      | _ => IO.println "unreadable"
    | _ => IO.println "no setup"
'''

# `0 < a.pop() < 9`: the middle once, and what comes after it only if the first comparison holds. It was refused before the
# translation evaluated each part once; a name bound in the middle still is.
CHAINS = '''
def bump(a: list[int]) -> int:
    a.append(len(a))
    return a[0]

def test(a: list[int]) -> int:
    n = 0
    if 0 < {} < bump(a):
        n = 1
    b = 2 >= {} != a.pop() <= 5
    while 0 < {} <= bump(a) and n < 30:
        n += 10
    return n if b else -n

def show(xs: list[int]) -> None:
    try:
        print(test(xs))
    except IndexError as error:
        print(error)
    print(xs)

if __name__ == "__main__":
    show([1])
    show([3, 2])
    show([9, 1, 5, 2])
    show([-1, 4, 0, 7, 3])
    show([2, 2, 2, 2, 2])
'''
CHAINED = '''
def test(a: list[int]) -> int:
    if 0 < {} < 9:
        return 1
    return 0
'''
BY_VALUE = ["return a[0] + a.pop(0)", "return len(a) * a.pop()", "a[0] += a.pop(0)\n    return a[0]",
            "a[a.pop() % 1] = a.pop()\n    return a[0] * 10 + len(a)", "return max(a[0], a.pop(0), a[0]) + a[0]",
            "return (a[0] + len(a)) * (a[1] - a.pop(0))"]


def reference(source):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        exec(compile(source, "<case>", "exec"), {"__name__": "__main__"})
    return out.getvalue()


def main():
    failed = []
    with Session(mode="run", heap=True, best_effort=False) as session:
        for name, case in CASES.items():
            source = HEAD + case
            expected = reference(source)
            result = session.translate(source)
            if not result.ok or result.degraded:
                failed.append(f"{name}: not translated: {result.error}")
                continue
            run = run_program(result.lean_code)
            if not run.ok or run.stdout != expected:
                failed.append(f"{name}: expected {expected!r}, got {run.stdout!r} {run.stderr[-600:]}")
            else:
                print(name, "agrees", expected.split("\n"))
        for name, (params, body, args, error) in MISSING.items():
            source = f"""def test({params}) -> int:
    {body}

if __name__ == "__main__":
    print(test({args}))
    print("after")
"""
            try:
                reference(source)
                raise AssertionError(name)
            except (LookupError, RuntimeError, OverflowError) as got:
                assert f"{type(got).__name__}: {got}" == error, (name, got)
            result = session.translate(source)
            run = run_program(result.lean_code, timeout=60) if result.ok and not result.degraded else result
            if run.ok or getattr(run, "stdout", None) != "" or error not in run.stderr:
                failed.append(f"{name}: expected {error}, got {run}")
        print(len(MISSING), "programs raise as in Python")
        scope = {}
        exec(HEAD + RAISES, scope)
        expected = []
        for x in (0, 1):
            a = [1]
            try:
                expected.append(f"{scope['test']([a], x)} {a}")
            except ValueError as error:
                expected.append(f"ValueError: {error} {a}")
        result = session.translate(HEAD + RAISES)
        run = run_program(result.lean_code + OBSERVE) if result.ok and not result.degraded else result
        if not run.ok or run.stdout.splitlines() != expected:
            failed.append(f"raise: expected {expected}, got {run}")
        else:
            print("raise agrees", expected)
        for middle in ("a.pop()", "a.pop(0)", "mutate(a)", "a[0]", "a[-1] + a.pop(0)", "len(a)"):
            source = HEAD + CHAINS.replace("{}", middle)
            result = session.translate(source)
            run = run_program(result.lean_code, timeout=60) if result.ok and not result.degraded else result
            if not run.ok or run.stdout != reference(source):
                failed.append(f"comparison of several parts with {middle}: expected {reference(source)}, got {run}")
        print("comparisons of several parts agree")
        # An argument by name that is not read is refused where the loop reads the list at each turn: it was dropped.
        for over in ("zip(a, b, strict=True)", "enumerate(a, begin=1)"):
            refused = session.translate(f"def test(a: list[int], b: list[int]) -> int:\n    k = 0\n    for x, y in {over}:\n        a.append(1)\n"
                                        "        k += x * y\n        if len(a) > 5:\n            break\n    return k\n")
            if refused.ok or "not supported" not in str(refused.error):
                failed.append(f"{over}: {refused.error or refused.lean_code[-900:]}")
        for middle in ("(k := a[0])", "(k := a.pop())"):
            refused = session.translate(HEAD + CHAINED.format(middle))
            if refused.ok or "would run twice" not in str(refused.error):
                failed.append(f"chained comparison with {middle}: not refused: {refused.error}")
    # By value a list has one name, and the same order holds for it.
    with Session(mode="run", best_effort=False) as session:
        for body in BY_VALUE:
            source = f"def test(a: list[int]) -> int:\n    {body}\n\nif __name__ == \"__main__\":\n    print(test([1, 2, 3, 4]))\n"
            result = session.translate(source)
            run = run_program(result.lean_code) if result.ok and not result.degraded else result
            if not run.ok or run.stdout != reference(source):
                failed.append(f"by value: {body}: expected {reference(source)}, got {run}")
        refused = session.translate("a = [3]\nif 0 < (k := a[0]) < 9:\n    print(k)\n")
        if refused.ok or "would run twice" not in str(refused.error):
            failed.append(f"chained comparison outside of a function: not refused: {refused.error}")
        # Only the function that holds the comparison is refused: the types of the rest of the file are inferred.
        source = "def g(x, y: int):\n    return x + y\n\ndef f(a: int, b: list[int]) -> bool:\n    return a <= b.pop() < 3\n"
        tree = json.loads(driver.translate_to_json(source, best_effort=True, infer_only=True))
        for heap in (False, True):
            first = session.client.infer_types(tree, heap=heap)["body"][0]["args"]["args"][0]
            if first.get("_ty", {}).get("id") != "int":
                failed.append(f"no type for x beside a refused comparison, heap={heap}: {first}")
        refused = session.translate(source)
        if refused.ok or "would run twice" not in str(refused.error):
            failed.append(f"chained comparison by value: not refused: {refused.error}")
    if failed:
        raise SystemExit("\n".join(failed))
    print("order of effects under --heap passed")


if __name__ == "__main__":
    main()
