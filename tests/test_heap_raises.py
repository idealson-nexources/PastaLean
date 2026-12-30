"""An operation that raises in Python raises in the translation too, or is refused (`--heap`).

Each function runs in CPython first. `REFUSED`: no Lean program, or one that Lean rejects; never another result.
"""
import sys

from pastalean.api import Session
from pastalean.backend.lean import run_program

INTS = "n: int, k: int"
LIST = "a: list[int], k: int"
TEXT = "s: str, k: int"
ROWS = "rows: list[list[int]]"
# name: parameters, type of the result, body, calls
CASES = {
    "mod": (INTS, "int", "return n % k", ("7, 0", "7, -2")),
    "floordiv": (INTS, "int", "return n // k", ("7, 0", "7, -2")),
    "div": (INTS, "float", "return n / k", ("7, 0", "7, 2")),
    "float div": ("n: float, k: float", "float", "return n / k + n // k", ("7.5, 0.0", "7.5, 2.0")),
    "pow": (INTS, "int", "return n ** k", ("0, -1", "2, 3", "2, 0")),
    "divmod": (INTS, "int", "q, r = divmod(n, k)\n    return q * 100 + r", ("7, 0", "7, -2")),
    "range": (INTS, "int", "t = 0\n    for i in range(0, n, k):\n        t += i\n    return t",
            ("7, 0", "7, 3", "-7, -2")),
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
    "try": (INTS, "int", "try:\n        return n % k\n    except ZeroDivisionError:\n        return -5",
            ("9, 0", "9, 4")),
    # calls and items
    "remove": (LIST, "int", "a.remove(k)\n    return len(a)", ("[1, 2], 5", "[1, 2, 1], 1")),
    "min": ("a: list[int]", "int", "return min(a)", ("[]", "[3, 2]")),
    "max": (LIST, "int", "a.append(1)\n    a.append(max([x for x in a if x > k]))\n    return len(a)",
            ("[9], 20", "[9], 4")),
    "max key": (LIST, "int", "return max(a, key=lambda x: -x)", ("[], 3", "[5, 4], 3")),
    "int": ("s: str", "int", "return int(s)",
            ("' -7 '", "'x'", "''", "'1_000'", "'1__0'", "'- 3'", "'1.0'", "'\"'", "'9' * 4301")),
    "int base": ("s: str, b: int", "int", "return int(s, b)", ("'0xFf', 16", "'0b12', 2", "'12', 37", "'1__0', 16")),
    "int float": ("x: float", "int", "return int(x)", ("-2.7", "float('inf')")),
    "float": ("s: str", "float", "return float(s)", ("' 1.5 '", "'x'", "''", "'1.5.2'")),
    "float int": ("n: int", "float", "return float(n)", ("3", "10 ** 400")),
    "text item": (TEXT, "str", "return s[k]", ("'abc', 3", "'abc', -1", "'abc', -4", "'', 0")),
    "tuple item": ("k: int", "int", "t = (1, 2, 3)\n    return t[k]", ("3", "-1", "-4")),
    "new item": (LIST, "int", "return sorted(a)[k]", ("[2, 1], 2", "[2, 1], 0")),
    "split item": (TEXT, "str", "return s.split(',')[k]", ("'a,b', 2", "'a,b', 1")),
    "text index": (TEXT, "int", "return s.index('a', k)", ("'aba', 1", "'abb', -1", "'aba', -9")),
    "index": (LIST, "int", "return a.index(k, 1)", ("[5, 2], 5", "[2, 2], 2")),
    "chr": ("k: int", "str", "return chr(k)", ("65", "-1", "1114112")),
    "ord": (TEXT, "int", "return ord(s[k:])", ("'ab', 1", "'ab', 0", "'ab', 2")),
    "slice": (LIST, "int", "return len(a[::k])", ("[1, 2, 3], 0", "[1, 2, 3], 2")),
    # an index beyond 64 bits
    "far item": (LIST, "int", "return a[k]", ("[7], 2 ** 63 - 1", "[7], 2 ** 63", "[7], -2 ** 63", "[7], -2 ** 63 - 1")),
    "far write": (LIST, "int", "a[k] = 1\n    return 1", ("[7], 2 ** 63 - 1", "[7], 2 ** 63", "[7], -2 ** 63", "[7], -2 ** 63 - 1")),
    "far augmented": (LIST, "int", "a[k] += 1\n    return 1", ("[7], 2 ** 63 - 1", "[7], 2 ** 63", "[7], -2 ** 63", "[7], -2 ** 63 - 1")),
    "far del": (LIST, "int", "del a[k]\n    return 1", ("[7], 2 ** 63 - 1", "[7], 2 ** 63", "[7], -2 ** 63", "[7], -2 ** 63 - 1")),
    "far pop": (LIST, "int", "return a.pop(k)", ("[7], 2 ** 63 - 1", "[7], 2 ** 63", "[7], -2 ** 63", "[7], -2 ** 63 - 1")),
    "far slice": (LIST, "int", "return len(a[k:]) * 10 + len(a[:k])", ("[7], 2 ** 70", "[7], -2 ** 70")),
    "far row": (ROWS + ", k: int", "int", "rows[k].append(1)\n    return 1", ("[[7]], 2 ** 63 - 1", "[[7]], 2 ** 63")),
    "far text": (TEXT, "str", "return s[k]", ("'a', 2 ** 63 - 1", "'a', 2 ** 63")),
    "far tuple": ("k: int", "int", "t = (1, 2)\n    return t[k]", ("2 ** 63 - 1", "-2 ** 63 - 1")),
    "text slice": (TEXT, "str", "return s[::k]", ("'abc', 0", "'abc', -1")),
    "split": ("s: str, t: str", "int", "return len(s.split(t))", ("'abc', ''", "'abc', 'b'")),
    "shift": (INTS, "int", "n <<= k\n    return n >> (k - 1)", ("1, -1", "1, 3", "1, 0")),
    "next": ("a: list[int]", "int", "return next(iter(a))", ("[]", "[3]")),
    "map": ("s: str", "int", "return sum(map(int, s.split()))", ("'1 2'", "'1 z'")),
    "loop": ("a: list[str]", "int", "t = 0\n    for x in a:\n        t += int(x)\n    return t",
            ("['1', '2']", "['1', 'z']")),
    "or": (TEXT, "bool", "return k >= len(s) or s[k] == 'a'", ("'abc', 5", "'abc', -5")),
    "while item": ("s: str", "int", "i = 0\n    while s[i] != 'x':\n        i += 1\n    return i", ("'abxc'", "'abc'")),
    "try int": ("s: str", "str", "try:\n        return str(int(s))\n    except ValueError as e:\n        return str(e)",
            ("'5'", "'z'")),
    "discard": ("s: str", "int", "int(s)\n    return 1", ("'1'", "'z'")),
    "constant": (INTS, "int", "return n % 7 + n // -2 + n ** 2 + k", ("9, 3",)),
    # `a, b = v`
    "unpack": ("s: str", "str", "p, q = s.split(',')\n    return p + q", ("'a,b'", "'a'", "'a,b,c'")),
    "unpack star": ("a: list[int]", "int", "p, *q, r = a\n    return p + len(q) + r", ("[1, 2, 3]", "[1]")),
    "unpack text": ("s: str", "str", "p, q = s\n    return q + p", ("'ab'", "'a'")),
    # the items after the first one too many are not read
    "unpack map": ("s: str", "int", "p, q = map(int, s.split())\n    return p - q",
                   ("'5 3'", "'5'", "'5 z'", "'5 3 1 z'")),
    "unpack loop": (ROWS, "int", "t = 0\n    for i, (p, q) in enumerate(rows):\n        t += i * p + q\n    return t",
                    ("[[1, 2], [3, 4]]", "[[1, 2], [3]]")),
    "unpack rows": (ROWS, "int", "p, q = rows\n    p.append(9)\n    return len(rows[0]) + len(q)",
                    ("[[1, 2], [3]]", "[[1, 2]]")),
    "unpack try": ("s: str", "str", "try:\n        p, q = s.split(',')\n    except ValueError as e:\n"
                   "        return str(e)\n    return p + q", ("'a,b'", "'a'", "'a,b,c'")),
    # an inner list that `pop` gives is the one that was there
    "pop row": (ROWS, "int", "r = rows[-1]\n    rows.pop().append(4)\n    return len(r)", ("[[1], [2, 3]]", "[]")),
    "pop row is": (ROWS, "bool", "r = rows[0]\n    return rows.pop(0) is r", ("[[1], [2, 3]]",)),
    "pop row item": (ROWS, "int", "return rows.pop()[1]", ("[[1], [2, 3]]", "[[1]]")),
    "pop value": ("d: dict[str, list[int]]", "int", "r = d['a']\n    q = d.pop('a')\n    q.append(3)\n"
                  "    return len(r) * 10 + len(d)", ("{'a': [1]}", "{'b': [1]}")),
    # libraries and other functions
    "sqrt": ("x: float", "float", "return math.sqrt(x)", ("-1.0", "4.0")),
    "log": ("x: float", "float", "return math.log(x)", ("0.0", "1.0")),
    "exp": ("x: float", "float", "return math.exp(x)", ("1000.0", "0.0")),
    "math pow": ("x: float, y: float", "float", "return math.pow(x, y)", ("0.0, -1.0", "2.0, 3.0")),
    "fmod": ("x: float, y: float", "float", "return math.fmod(x, y)", ("1.0, 0.0", "5.0, 3.0", "5.0, float('inf')")),
    "floor": ("x: float", "int", "return math.floor(x)", ("float('inf')", "-2.5")),
    "factorial": ("n: int", "int", "return math.factorial(n)", ("-1", "5")),
    "isqrt": ("n: int", "int", "return math.isqrt(n)", ("-1", "17")),
    "comb": (INTS, "int", "return math.comb(n, k)", ("-1, 2", "5, -1", "5, 2")),
    "map sqrt": ("a: list[float]", "float", "return sum(map(math.sqrt, a))", ("[4.0]", "[4.0, -1.0]")),
    "pow modulo": ("n: int, e: int, k: int", "int", "return pow(n, e, k)",
                   ("3, -1, 7", "2, -1, 4", "2, 2, 0", "3, 5, -7", "3, -2, -7", "6, 0, 1", "7, 0, -5")),
    "reduce": ("a: list[int]", "int", "from functools import reduce\n    return reduce(lambda p, q: p + q, a)",
               ("[]", "[1, 2]")),
    "round": ("x: float", "int", "return round(x)", ("float('inf')", "2.5")),
    "large div": (INTS, "float", "return n / k", ("10 ** 400, 1", "10 ** 400, 10 ** 399")),
    "partition": ("s: str, t: str", "str", "return s.partition(t)[0]", ("'abc', ''", "'abc', 'b'")),
    "center": ("s: str, t: str", "str", "return s.center(6, t) + s.ljust(3, t)", ("'a', ''", "'a', 'xy'", "'a', '*'")),
    "math key": ("a: list[float]", "float", "return max(a, key=math.sqrt)", None),
    "math value": ("x: float", "float", "g = math.sqrt\n    return g(x)", ("4.0", "-1.0")),
    "unpack in comprehension": (ROWS, "int", "return sum([p * q for p, q in rows])", None),
    # an integer to a negative power is a float
    "float result": (INTS, "float", "return n ** k", None),
    # Python stops at the first answer
    "any": (LIST, "bool", "return any(x % k == 1 for x in a)", None),
    "both": (LIST, "int", "return len([x % k for x in a if x // k])", None),
    "key": (LIST, "int", "return max(a, key=lambda x: x % k)", None),
    "key function": ("a: list[str]", "str", "return max(a, key=int)", None),
    "function value": ("a: list[str]", "int", "f = int\n    return f(a[0])", None),
    # an item of a lazy `map` is read, and fails, in the loop
    "lazy map": ("s: str", "int", "t = 0\n    for x in map(int, s.split()):\n        t += x\n    return t", None),
}
#: Statements of the module itself: nothing there can raise Python's exceptions.
TOP = ["s = 'ab'\nn = s[5]\n", "n = int(input())\nprint(n)\n", "a = 7\nprint(a // (a - 7))\n"]
REFUSED = {"float result": "2, -1", "any": "[4, 0], 3", "both": "[4], 2", "key": "[4, 5], 3",
           "key function": "['z']", "function value": "['z']", "lazy map": "'1 z'", "math key": "[4.0]",
           "unpack in comprehension": "[[1, 2]]"}
#: A container that would hold itself, and the line that puts it there.
HOLDS = [("saved = []\n    saved.append(saved)", 3), ("p = []\n    q = []\n    p.append(q)\n    q.append(p)", 5),
         ("p = []\n    q = p\n    q.insert(0, [p])", 4)]


def program(params, returns, body, call):
    return ("import math\n" if "math." in body else "") + f"""def f({params}) -> {returns}:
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
                unlimited = sys.get_int_max_str_digits()  # `pastalean` lifts the limit of this process
                sys.set_int_max_str_digits(sys.int_info.default_max_str_digits)
                try:
                    expected = (True, f"{eval(f'f({call})', scope)}\n")
                except Exception as error:
                    # the message of 3.13 for `0 ** -1` is another one
                    text = f": {error}" if name != "pow" and str(error) else ""
                    expected = (False, type(error).__name__ + text)
                finally:
                    sys.set_int_max_str_digits(unlimited)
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
                same = said == expected[1] if run.ok else said == "" and expected[1] in run.stderr
                if run.ok != expected[0] or not same:
                    failed.append(f"{name} ({call}): expected {expected}, got {run}")
        for source in TOP:
            result = session.translate(source)
            if result.ok and not result.degraded or "top of the module" not in str(result.error):
                failed.append(f"not refused: {source!r}")
        for body, line in HOLDS:
            result = session.translate(f"def f() -> int:\n    {body}\n    return 1\n")
            if result.ok or f"line {line}: " not in result.error or "hold itself" not in result.error:
                failed.append(f"not refused: {body!r}: {result}")
    if failed:
        raise SystemExit("\n".join(failed))
    print(f"{runs} calls end as in Python, {len(REFUSED) + len(TOP) + len(HOLDS)} forms refused")


if __name__ == "__main__":
    main()
