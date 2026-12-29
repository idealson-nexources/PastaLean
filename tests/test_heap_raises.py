"""An operation that raises in Python raises in the translation too, or is refused (`--heap`).

Each function runs in CPython first. `REFUSED`: no Lean program, or one that Lean rejects; never another result.
"""
from pastalean.api import Session
from pastalean.backend.lean import run_program

INTS = "n: int, k: int"
LIST = "a: list[int], k: int"
# name: parameters, type of the result, body, calls
CASES = {
    "mod": (INTS, "int", "return n % k", ("7, 0", "7, -2")),
    "floordiv": (INTS, "int", "return n // k", ("7, 0", "7, -2")),
    "div": (INTS, "float", "return n / k", ("7, 0", "7, 2")),
    "float div": ("n: float, k: float", "float", "return n / k + n // k", ("7.5, 0.0", "7.5, 2.0")),
    "pow": (INTS, "int", "return n ** k", ("0, -1", "2, 3", "2, 0")),
    "divmod": (INTS, "int", "q, r = divmod(n, k)\n    return q * 100 + r", ("7, 0", "7, -2")),
    "range": (INTS, "int", "t = 0\n    for i in range(0, n, k):\n        t += i\n    return t", ("7, 0", "7, 3", "-7, -2")),
    "assert": (INTS, "int", "assert k > 0\n    return n", ("7, 0", "7, 1")),
    "assert text": (INTS, "int", "assert k > 0, 'k is ' + str(k)\n    return n", ("7, 0", "7, 1")),
    "augmented": (INTS, "int", "n %= k\n    n //= k\n    return n", ("7, 0", "7, 3")),
    "augmented item": (LIST, "int", "a[1] %= k\n    return a[1]", ("[1, 7], 0", "[1, 7], 4")),
    # the write before the operation is done, the one after it is not
    "order": (LIST, "int", "a.append(1)\n    a.append(a[0] % k)\n    return len(a)", ("[9], 0", "[9], 4")),
    # what Python does not evaluate does not raise
    "and": (INTS, "bool", "return k != 0 and n % k == 1", ("7, 0", "7, 3")),
    "if": (INTS, "int", "return n % k if k else -1", ("7, 0", "7, 3")),
    "chain": (INTS, "bool", "return 0 < n % k < 3", ("9, 0", "9, 4")),
    "while": (INTS, "int", "while n % k != 0:\n        n += 1\n    return n", ("7, 0", "7, 4")),
    "element": (LIST, "int", "return sum([x % k for x in a])", ("[4, 5], 0", "[4, 5], 3", "[], 0")),
    "test": (LIST, "int", "return len([x for x in a if x % k == 1])", ("[4, 5], 0", "[4, 5], 3")),
    "try": (INTS, "int", "try:\n        return n % k\n    except ZeroDivisionError:\n        return -5", ("9, 0", "9, 4")),
    "constant": (INTS, "int", "return n % 7 + n // -2 + n ** 2 + k", ("9, 3",)),
    # an integer to a negative power is a float
    "float result": (INTS, "float", "return n ** k", None),
    # Python stops at the first answer
    "any": (LIST, "bool", "return any(x % k == 1 for x in a)", None),
    "both": (LIST, "int", "return len([x % k for x in a if x // k])", None),
    "key": (LIST, "int", "return max(a, key=lambda x: x % k)", None),
}
REFUSED = {"float result": "2, -1", "any": "[4, 0], 3", "both": "[4], 2", "key": "[4, 5], 3"}


def program(params, returns, body, call):
    return f"""def f({params}) -> {returns}:
    {body}

if __name__ == "__main__":
    print(f({call}))
"""


def main():
    failed, runs = [], 0
    with Session(mode="run", heap=True, best_effort=False) as session:
        for name, (params, returns, body, calls) in CASES.items():
            for call in calls or (REFUSED[name],):
                source = program(params, returns, body, call)
                scope = {}
                exec(source, scope)
                try:
                    expected = (True, f"{eval(f'f({call})', scope)}\n")
                except Exception as error:
                    # the message of 3.13 for `0 ** -1` is another one
                    expected = (False, f"{type(error).__name__}" + (f": {error}" if name != "pow" and str(error) else ""))
                result = session.translate(source)
                if not calls and (not result.ok or result.degraded):
                    continue
                run = run_program(result.lean_code, timeout=60) if result.ok and not result.degraded else result
                if not calls:
                    if run.ok:
                        failed.append(f"{name}: not refused: {run}")
                    continue
                runs += 1
                said = getattr(run, "stdout", None)
                if run.ok != expected[0] or (said != expected[1] if run.ok else said != "" or expected[1] not in run.stderr):
                    failed.append(f"{name} ({call}): expected {expected}, got {run}")
    if failed:
        raise SystemExit("\n".join(failed))
    print(f"{runs} calls end as in Python, {len(REFUSED)} forms refused")


if __name__ == "__main__":
    main()
