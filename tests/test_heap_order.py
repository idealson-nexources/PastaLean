"""An argument may write to the list that a method or an assignment is about to change (`--heap`).

Each program runs in CPython first; the translation must print the same, or be refused with a reason.
"""
import contextlib
import io

from pastalean.api import Session
from pastalean.backend.lean import run_program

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
      let out := match out with | .ok n => s!"{n}" | .error e => s!"{e}"
      match PastaLean.runFrom (PastaLean.readRef a) heap with
      | (.ok content, _) => IO.println s!"{out} {content}"
      | _ => IO.println "unreadable"
    | _ => IO.println "no setup"
'''

# `rows[0][0] += g(rows)`: the target would be evaluated a second time, after `g` changed it.
REFUSED = '''
def test(rows: list[list[int]]) -> int:
    rows[0][0] += replace(rows)
    return len(rows[0])

if __name__ == "__main__":
    print(test([[1]]))
'''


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
        refused = session.translate(HEAD + REFUSED)
        if refused.ok or "augmented assignment" not in str(refused.error):
            failed.append(f"augmented assignment: not refused: {refused.error}")
    if failed:
        raise SystemExit("\n".join(failed))
    print("order of effects under --heap passed")


if __name__ == "__main__":
    main()
