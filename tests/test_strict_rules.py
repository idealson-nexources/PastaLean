"""Admission by rules: new functions and renamed ones pass; captures, invented facts and hidden writes do not.

Needs a backend. Every admission here comes with a theorem that the kernel accepted on the emitted definition.
Only the rules for one function are tried: `test_strict_blocks.py` runs what `calls` and `blocks` take of the forms that these
refuse."""
import copy
import re

from pastalean import Session, strict
from pastalean.strict import candidate, propose, Outside
import ast

ADMITTED = {
    # name: (mode, facts, reads, writes)
    "def read_count(xs: list[int]) -> int:\n    return len(xs)\n":
        ("value", [["live-int-list", 0], ["builtin-len"]], [[0]], []),
    "def poly(n: int, m: int) -> int:\n    return n * n - (m - 3) * -m\n":
        ("value", [["exact-int", 0], ["exact-int", 1]], [], []),
    "def seven() -> int:\n    return 7\n": ("value", [], [], []),
    "def spread(r: list[list[int]], xs: list[int]) -> int:\n    return len(r[1]) - len(r) + len(xs)\n":
        ("value", [["live-list-of-int-lists", 0], ["at-least-edges", 0, 2], ["live-int-list", 1], ["builtin-len"]],
         [[0, 1], [0], [1]], []),
    "def push(a: list[int], x: int) -> None:\n    a.append(x)\n":
        ("heap", [["live-int-list", 0], ["exact-int", 1], ["append-succeeds"]], [], [[0]]),
    "def two(a: list[int], b: list[int], x: int) -> int:\n    a.append(x)\n    b.append(x + 1)\n    return len(a) + len(b)\n":
        ("heap", [["live-int-list", 0], ["live-int-list", 1], ["exact-int", 2], ["builtin-len"],
                  ["append-succeeds"]], [[0], [1]], [[0], [1]]),
    "def deep(r: list[list[int]], a: list[int]) -> int:\n    a.append(len(a))\n    r[3].append(len(a) - len(r[0]))\n    return len(a) * len(r)\n":
        ("heap", [["live-list-of-int-lists", 0], ["at-least-edges", 0, 4], ["live-int-list", 1], ["builtin-len"],
                  ["append-succeeds"]], [[1], [1], [0, 0], [1], [0]], [[1], [0, 3]]),
    "def log(a: list[int], x: int) -> None:\n    a.append(len(a) * x)\n    raise ValueError('full: \"é\"')\n":
        ("heap", [["live-int-list", 0], ["exact-int", 1], ["builtin-len"], ["builtin-ValueError"],
                  ["append-succeeds"]], [[0]], [[0]]),
}

#: Integer functions with a flow: (source, body of the certificate, changes of the emitted Lean to refuse).
FLOW = [
    ("""def sign(n: int) -> int:
    if n > 0:
        return 1
    elif n == 0:
        return 0
    else:
        return -1
""", "if v0 > 0 [ return 1; ] else [ if v0 == 0 [ return 0; ] else [ return (-1); ]; ]; ",
     [("n > (0 : Int)", "n < (0 : Int)"), ("n > (0 : Int)", "(0 : Int) > n"), ("n > (0 : Int)", "n ≥ (0 : Int)"),
      ("then (1 : Int) else if", "then -(1 : Int) else if"),
      ("if n == (0 : Int) then (0 : Int) else -(1 : Int)", "-(1 : Int)")]),
    ("""def clamp(n: int, lo: int, hi: int) -> int:
    r = n
    if n < lo:
        r = lo
    elif n > hi:
        r = hi
    return r
""", None, [("r := lo", "r := hi"), ("n < lo", "lo < n"), ("n > hi", "hi > n"), ("n > hi", "False")]),
    ("""def gap(a: int, b: int) -> int:
    if a <= b:
        c: int = b - a
        if c >= 3:
            return c
    return 1
""", None, [("a ≤ b", "a < b"), ("a ≤ b", "b ≤ a"), ("c ≥ (3 : Int)", "¬ c ≥ (3 : Int)"), ("return c", "return (1 : Int)")]),
    ("""def late(a: int) -> int:
    if a != 2:
        c = 1
    else:
        c = 2
    c *= a
    return c
""", None, [("a != (2 : Int)", "a == (2 : Int)"), ("c := (2 : Int)", "pure ()")]),
    ("""def weighted(x: int) -> int:
    if x < 0:
        x = -x
    total = 0
    for i in range(3):
        total += x
    return total
""", "if v0 < 0 [ v0 = (-v0); ] else [ ]; v1 = 0; for v2 in range(3) [ v1 = (v1 + v0); ]; return v1; ",
     [("pyRange (3 : Int)", "pyRange (4 : Int)"), ("pyRange (3 : Int)", "pyRange (3 : Int) (0 : Int) (2 : Int)"),
      ("total +ₚ x", "total +ₚ (2 : Int) *ₚ x"), ("total +ₚ x", "total -ₚ x"), ("total : Int := (0 : Int)", "total : Int := (1 : Int)"),
      ("x := -x", "x := x"), ("x < (0 : Int)", "x > (0 : Int)")]),
    ("""def square(n: int, w: int) -> int:
    total = 0
    for i in range(n):
        total = total + w * (2 * i + 1)
    return total
""", None, [("pyRange n", "pyRange (n +ₚ (1 : Int))"), ("pyRange n", "pyRange w"), ("(2 : Int) *ₚ i", "(3 : Int) *ₚ i"),
            ("w *ₚ", "n *ₚ"), ("pyRange n", "pyRange n (1 : Int)")]),
    ("""def steps(n: int, k: int) -> int:
    a = 1
    b = k
    if n > 3:
        for _ in range(n + 1):
            d = a * k
            if d >= b:
                a += b
            b = b + 1
    else:
        a = 9
    for j in range(k):
        n = n - j
    if a == b:
        return a
    return b - a * n
""", None, [("b := b +ₚ (1 : Int)", "b := b +ₚ (2 : Int)"), ("d ≥ b", "d > b"), ("n := n -ₚ j", "n := n +ₚ j"),
            ("return a", "return b -ₚ a")]),
]

#: Functions with lists besides: (mode, source, changes of the emitted Lean to refuse).
LISTS = [
    ("value", """def ranked(xs: list[int]) -> int:
    i, acc = 0, 0
    while i < len(xs):
        acc += (i + 1) * xs[i]
        i += 1
    return acc
""", [("(i +ₚ (1 : Int)) *ₚ", "i *ₚ"), ("i < PastaLean", "i ≤ PastaLean"), ("i := i +ₚ (1", "i := i +ₚ (2"),
      ("i : Int := (0", "i : Int := (1")]),
    ("value", """def backwards(xs: list[int], k: int) -> int:
    i = len(xs) - 1
    n = 0
    while i >= 0:
        if xs[i] > k:
            n += 1
        i -= 1
    return n + i
""", [("i ≥ (0", "i > (0"), ("n +ₚ (1", "n +ₚ (2"), ("-ₚ (1 : Int)\n      let", "-ₚ (2 : Int)\n      let")]),
    ("value", """def local(x: int) -> int:
    xs = [x]
    xs.append(x + 1)
    return xs[1]
""", [("(1 : Int)⦌", "(0 : Int)⦌"), ("(1 : Int)⦌", "(2 : Int)⦌"), ("#[x]", "#[]"), ("x +ₚ (1", "x +ₚ (2")]),
    ("value", """def squares(n: int) -> int:
    xs: list[int] = []
    for i in range(n):
        xs.append(i * i)
    total = 0
    for x in xs:
        total += x
    return total + len(xs)
""", [("pyArrayAppend xs (i *ₚ i)", "pyArrayAppend xs i"), ("pyRange n", "pyRange (n +ₚ (1 : Int))"), ("total +ₚ x", "total -ₚ x"), ("PastaLean.pyLen xs", "n")]),
    ("value", """def byindex(n: int) -> int:
    xs: list[int] = []
    for i in range(n):
        xs.append(i * i)
    total = 0
    for i in range(len(xs)):
        total += xs[i]
    return total
""", [("xs⦋i⦌", "xs⦋(0 : Int)⦌"), ("pyRange (PastaLean.pyLen xs)", "pyRange n +ₚ [n]"), ("xs⦋i⦌", "xs⦋-i⦌")]),
    ("value", """def guarded(xs: list[int], k: int) -> int:
    if k >= 0:
        if k < len(xs):
            return xs[k]
    return 0
""", [("k ≥ (0", "k > (0"), ("xs⦋k⦌", "xs⦋-k⦌"), ("k < Past", "k ≤ Past")]),
    ("value", """def branches(a: int, b: int) -> int:
    xs = [a, b]
    if a < b:
        xs.append(a)
    else:
        xs.append(b)
        xs.append(a)
    return xs[2] + len(xs) + xs[-1]
""", [("a < b", "b < a"), ("xs := PastaLean.pyArrayAppend xs b\n", ""), ("(-1 : Int)⦌", "(1 : Int)⦌")]),
    ("value", """def weighted_sum(xs: list[int]) -> int:
    total = 0
    i = 0
    for x in xs:
        total += i * x
        i += 1
    return total
""", [("i *ₚ x", "x"), ("i +ₚ (1", "i +ₚ (2"), ("i : Int := (0", "i : Int := (1")]),
    ("value", """def filtered(xs: list[int], low: int) -> int:
    kept: list[int] = []
    for x in xs:
        if x > low:
            kept.append(x)
    return len(kept)
""", [("x > low", "x ≥ low"), ("pyLen kept", "pyLen xs"), ("#[]", "#[low]")]),
    ("value", """def two(n: int) -> int:
    a: list[int] = []
    b = [1]
    for i in range(n):
        a.append(i)
        b.append(i)
    s = 0
    for i in range(len(a)):
        s += a[i] * b[i + 1]
    return s
""", [("pyArrayAppend b i", "pyArrayAppend b (i +ₚ (1 : Int))"), ("b⦋i +ₚ (1 : Int)⦌", "b⦋i⦌"), ("#[(1 : Int)]", "#[]")]),
    ("heap", """def inbranch(xs: list[int], x: int) -> int:
    if x > 0:
        xs.append(x)
    return len(xs)
""", [("x > (0", "x < (0"), ("__hc_l x", "__hc_l (0 : Int)"), ("readRefM xs", "allocM [x]")]),
    ("heap", """def both(xs: list[int], ys: list[int], x: int) -> int:
    n = len(xs)
    if n < x:
        xs.append(x)
        n = n + 1
    else:
        ys.append(n)
    return n + len(ys)
""", [("n < x", "x < n"), ("modifyRefM ys", "modifyRefM xs"), ("n := n +ₚ (1 : Int)", "pure ()"), ("readRefM ys)\n", "readRefM xs)\n")]),
    ("heap", """def withlocal(xs: list[int], x: int) -> int:
    tmp = [x]
    if x > 0:
        tmp.append(x)
        xs.append(len(tmp))
    return len(tmp)
""", [("allocM [x]", "allocM []"), ("modifyRefM tmp", "modifyRefM xs"), ("p'_hc_r_1 := xs", "p'_hc_r_1 := tmp"), ("(← PastaLean.allocM [x])", "xs")]),
    ("heap", """def nothing(xs: list[int], x: int) -> None:
    y = x * 2
    if y > 0:
        xs.append(y)
    else:
        xs.append(0)
""", [("y > (0", "y ≥ (0"), ("__hc_l y", "__hc_l x")]),
    ("heap", """def items(xs: list[int], n: int) -> int:
    if xs[n] > xs[0]:
        xs.append(xs[n - 1])
        return 1
    ys = [n]
    ys.append(xs[-1])
    return ys[1] + ys[n]
""", [("(-1 : Int)", "(0 : Int)"), ("(0 : Int)) then", "(1 : Int)) then"), ("n -ₚ", "n +ₚ")]),
    ("value", """def remade(n: int) -> int:
    total = 0
    for i in range(n):
        row = [i, n]
        row.append(total)
        total = row[0] + row[-1]
    return total
""", [("#[i, n]", "#[n, i]")]),
]

#: Lists refused, with the reason of the decision and a part of its detail or of the backend's answer.
KEPT_OUT = [
    # A `while` that never ends, one whose end is not proved, and an index that its test does not keep inside.
    ("def f(n: int) -> int:\n    while n > 0:\n        n += 1\n    return n\n",
     "certificate-refused", "is not proved to be the one"),
    ("def f(n: int) -> int:\n    i = 0\n    while i != n:\n        i += 1\n    return i\n",
     "certificate-refused", "is not proved to be the one"),
    ("def f(xs: list[int]) -> int:\n    i = 0\n    while i <= len(xs):\n        i += xs[i]\n    return i\n",
     "certificate-refused", "is not proved to be the one"),
    # An index that may be outside: an `IndexError` that the emitted total index would hide.
    ("def f(n: int) -> int:\n    xs = [n]\n    return xs[1]\n", "certificate-refused", "an index is not proved"),
    ("def f(n: int) -> int:\n    xs = [n]\n    return xs[n]\n", "certificate-refused", "an index is not proved"),
    ("def f(xs: list[int]) -> int:\n    return xs[0]\n", "certificate-refused", "an index is not proved"),
    ("def f(xs: list[int], k: int) -> int:\n    if k <= len(xs):\n        return xs[k]\n    return 0\n",
     "certificate-refused", "an index is not proved"),
    ("def f(n: int) -> int:\n    xs: list[int] = []\n    for i in range(n):\n        xs.append(i)\n    return xs[0]\n",
     "certificate-refused", "an index is not proved"),
    ("def f(n: int) -> int:\n    xs = [n]\n    t = 0\n    for i in range(n):\n        t += xs[i]\n    return t\n",
     "certificate-refused", "is not proved to be the one"),
    # Another name reaches the list.
    ("def f(n: int) -> int:\n    xs = [n]\n    ys = xs\n    ys.append(1)\n    return len(xs)\n",
     "local-list-escapes", "xs is given a second name"),
    ("def f(n: int) -> list[int]:\n    xs = [n]\n    return xs\n", "local-list-escapes", "xs is returned"),
    ("def f(n: int, sink: list[list[int]]) -> int:\n    xs: list[int] = []\n    sink.append(xs)\n    xs.append(n)\n    return len(xs)\n",
     "local-list-escapes", "xs is stored"),
    ("def f(n: int) -> int:\n    xs = [n]\n    g(xs)\n    return len(xs)\n", "local-list-escapes", "xs is passed"),
    ("def f(n: int) -> int:\n    xs = [n]\n    return sum(xs)\n", "local-list-escapes", "xs is passed"),
    ("def f(n: int) -> int:\n    xs = [n]\n    ys = [xs]\n    return len(ys)\n", "local-list-escapes", "xs is stored"),
    ("def f(n: int) -> int:\n    xs = [n]\n    def g() -> None:\n        xs.append(1)\n    g()\n    return len(xs)\n",
     "local-list-escapes", "xs is captured"),
    ("def f(a: list[int], b: list[list[int]]) -> None:\n    b.append(a)\n", "unsupported-effects-or-types", ""),
    ("def f(n: int) -> int:\n    xs = [n]\n    print(len(xs), xs[0])\n    return n\n", "unsupported-effects-or-types", "Call"),
    # The list that a loop goes through is changed in it.
    ("def f(n: int) -> int:\n    xs = [n]\n    for x in xs:\n        if x < 5:\n            xs.append(x + 1)\n    return len(xs)\n",
     "certificate-refused", "unbound-name"),
    # Bound on some paths alone.
    ("def f(n: int) -> int:\n    if n > 0:\n        xs = [n]\n    return len(xs)\n", "certificate-refused", "unbound-name"),
    ("def f(n: int) -> int:\n    for i in range(n):\n        xs = [n]\n    return len(xs)\n", "certificate-refused", "unbound-name"),
    # In heap mode the loops are not proved.
    ("def f(xs: list[int], n: int) -> None:\n    for i in range(n):\n        xs.append(i)\n",
     "unsupported-effects-or-types", "loop-in-heap-mode"),
    ("def f(n: int) -> int:\n    xs = [n]\n    xs[0] = 1\n    return len(xs)\n", "unsupported-effects-or-types", ""),
    ("def f(n: int) -> int:\n    xs = [n]\n    xs += [1]\n    return len(xs)\n", "unsupported-effects-or-types", ""),
    ("def f(n: int) -> int:\n    xs = [n]\n    xs.pop()\n    return len(xs)\n", "unsupported-effects-or-types", ""),
    ("def f(n: int) -> int:\n    xs = [n]\n    return len(xs[0:1])\n", "unsupported-effects-or-types", ""),
    ("def f(n: int) -> int:\n    xs = [n]\n    xs = 3\n    return xs\n", "unsupported-effects-or-types", ""),
    ("def f(xs: list[int]) -> int:\n    xs = [1]\n    return len(xs)\n", "unsupported-effects-or-types", ""),
    ("def f(n: int) -> int:\n    xs = [True]\n    return len(xs)\n", "unsupported-effects-or-types", ""),
]

#: Operations that raise in Python and have a default in value mode: none is admitted, whoever proposes it.
#: The last part is the body that a proposer who forgets the exception would write.
FAILING = [
    ("n: int, k: int", "return n % k", "return (v0 % v1); "),
    ("n: int, k: int", "return n // k", "return (v0 // v1); "),
    ("n: int, k: int", "return n ** k", "return (v0 ** v1); "),
    ("n: int, k: int", "n %= k\n    return n", "v0 = (v0 % v1); return v0; "),
    ("n: int, k: int", "q, r = divmod(n, k)\n    return q + r", "return ((v0 // v1) + (v0 % v1)); "),
    ("n: int, k: int", "t = 0\n    for i in range(0, n, k):\n        t += i\n    return t",
     "v2 = 0; for v3 in range(v0) [ v2 = (v2 + v3); ]; return v2; "),
    ("n: int, k: int", "assert k > 0\n    return n + k", "return (v0 + v1); "),
    ("n: int, k: int", "xs = [n, k]\n    return xs.pop()", "v2 = [v0, v1]; return v1; "),
    ("n: int, k: int", "xs = [n]\n    xs.pop(k)\n    return len(xs)", "v2 = [v0]; return 0; "),
    ("n: int, k: int", "xs = [n]\n    del xs[k]\n    return len(xs)", "v2 = [v0]; return 0; "),
]

#: Inside of the grammar, refused by the check on paths.
PATHS = [
    "def f(n: int) -> int:\n    if n > 0:\n        c = 1\n    return c\n",
    "def f(n: int) -> int:\n    for i in range(n):\n        c = 1\n    return c\n",
    "def f(n: int) -> int:\n    for i in range(n):\n        pass\n    return i\n",
    "def f(n: int) -> int:\n    if n > 0:\n        return 1\n",
    "def f(n: int) -> int:\n    if n > 0:\n        return 1\n    else:\n        return 2\n    n = 3\n",
    "def f(n: int) -> int:\n    for i in range(n):\n        return i\n    return 0\n",
    "def f(n: int) -> int:\n    t = 0\n    for i in range(n):\n        i = i + 1\n        t = t + i\n    return t\n",
    "def f(n: int) -> int:\n    t = 0\n    for n in range(n):\n        t = t + n\n    return t\n",
    "def f(n: int) -> int:\n    t = 0\n    for i in range(n):\n        for j in range(i):\n            t += j\n    return t\n",
]

OUTSIDE = [
    "def f(n: int) -> int:\n    range = n\n    return range\n",
    "def f(range: int) -> int:\n    return range\n",
    "def f(n: int) -> int:\n    f = n\n    return f\n",
    "def f(n: int) -> int:\n    for f in range(n):\n        n = 1\n    return n\n",
    "def f(n: int) -> int:\n    for i in range(1, n):\n        n = 1\n    return n\n",
    "def f(n: int) -> int:\n    while n > 0:\n        n = n - 1\n    else:\n        n = 2\n    return n\n",
    "def f(n: int) -> int:\n    while n:\n        n = n - 1\n    return n\n",
    "def f(n: int) -> int:\n    for i in range(n):\n        n = 1\n    else:\n        n = 2\n    return n\n",
    "def f(n: int) -> int:\n    for i in range(n):\n        break\n    return n\n",
    "def f(n: int) -> int:\n    if 0 < n < 3:\n        n = 1\n    return n\n",
    "def f(n: int) -> int:\n    if n:\n        n = 1\n    return n\n",
    "def f(n: int) -> int:\n    if n is 0:\n        n = 1\n    return n\n",
    "def f(n: int) -> int:\n    a = b = n\n    return a\n",
    "def f(n: int) -> int:\n    a, b = n, 1\n    return a\n",
    "def f(n: int) -> int:\n    a: bool = n\n    return a\n",
    "def f(n: int) -> int:\n    n //= 2\n    return n\n",
    "def f(n: int) -> int:\n    if n > 0:\n        t = u\n        u = 1\n    return 0\n",
    "def f(n: int) -> int:\n    if n > 0:\n        print(n)\n    return 0\n",
    # A name of the fragment captured by the function or by a parameter, or used twice.
    "def len(xs: list[int]) -> int:\n    return len(xs)\n",
    "def f(xs: list[int], len: int) -> int:\n    return len(xs)\n",
    "def ValueError(x: int) -> None:\n    raise ValueError('x')\n",
    "def f(f: int) -> int:\n    return f\n",
    "def f(x: int) -> int:\n    return y\n",
    # Observable things that the fragment does not know.
    "def f(x: int) -> int:\n    print(x)\n    return x\n",
    "def f(x: int) -> int:\n    global y\n    return x\n",
    "def f(a: list[int]) -> list[int]:\n    return a\n",
    "def f(a: list[int], x: int) -> int:\n    a.append(x)\n    return x\n    a.append(x)\n",
    "def f(x: int) -> int:\n    return True\n",
    "def f(x: int) -> int:\n    return 1.0\n",
    "def f(x: int) -> int:\n    return x // 2\n",
    "def f(x: int) -> bool:\n    return x\n",
    "def f(x: int, y: int = 2) -> int:\n    return x + y\n",
    "def f(x) -> int:\n    return x\n",
    "def f(x: int) -> None:\n    raise ValueError('\\ud800')\n",
    "x: int = 1\ndef f(x: int) -> int:\n    return x\n",
]


def refused(session, ir, certificate, code, stage, why=""):
    v = session.certify(ir, certificate, code)
    assert v["result"] and not v["accepted"] and v["stage"] == stage and why in v["why"], v


def rename(source):
    """Every name of the function replaced, coherently."""
    fn = ast.parse(source).body[0]
    names = {fn.name, *(a.arg for a in fn.args.args),
             *(n.id for n in ast.walk(fn) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store))}
    # Not the annotation `x: int`, whose name is replaced as any other; `(?<!')` spares the messages.
    return re.sub(r"(?<!['\"])\b(" + "|".join(names) + r")\b", lambda m: "new_" + m[1], source)


def flows(s):
    count = 0
    for source, body, changes in FLOW:
        info, result = s.strict_candidate(source.encode())
        assert result is not None, info
        cert, code, ir = info["certificate"], result.lean_code, info["trace"]["frontend"]
        assert info["rule"] == "flow" and info["mode"] == "value" and cert["reads"] == cert["writes"] == []
        assert body is None or cert["body"] == body, cert["body"]
        assert (["builtin-range"] in cert["facts"]) == ("range(" in source)
        assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
        other, again = s.strict_candidate(rename(source).encode())
        assert again is not None, other
        assert other["proved"]["function"] == info["proved"]["function"] and other["certificate"] == cert
        assert again.lean_code != code
        for old, new in changes:
            assert old in code, (old, code)
            refused(s, ir, cert, code.replace(old, new, 1), "emitted", "not the function of the source")
            count += 1
        for i in range(len(cert["facts"])):
            refused(s, ir, {**cert, "facts": cert["facts"][:i] + cert["facts"][i + 1:]}, code, "certificate", "facts")
        refused(s, ir, {**cert, "facts": cert["facts"] + [["positive", 0]]}, code, "certificate", "unknown fact")
        refused(s, ir, {**cert, "writes": [[0]]}, code, "certificate", "writes")
        refused(s, ir, {**cert, "mode": "heap"}, code, "certificate", "mode")
        refused(s, ir, {**cert, "body": cert["body"].replace("v0", "v1")}, code, "certificate", "body")
    # A variable that is never read stays in the IR, and in what is proved. Without it, the IR is another function.
    source = "def f(n: int) -> int:\n    a = n\n    return n\n"
    info, result = s.strict_candidate(source.encode())
    assert result and info["certificate"]["body"] == "v1 = v0; return v0; ", info
    refused(s, s.to_json_ir(source.replace("    a = n\n", "")), info["certificate"], result.lean_code, "certificate", "body")
    for source in PATHS:
        info, result = s.strict_candidate(source.encode())
        assert result is None and info["error"]["stage"] == "certificate", (source, info)
        assert info["error"]["why"] == "unbound-name-or-end-without-return", (source, info)
    # The bound changed in the IR and in the Lean together: only the reading of CPython's tree tells.
    source = next(f[0] for f in FLOW if "weighted" in f[0])
    info, result = s.strict_candidate(source.encode())
    ir = copy.deepcopy(info["trace"]["frontend"])
    ir["body"][0]["body"][2]["iter"]["args"][0]["value"] = 4
    refused(s, ir, info["certificate"], result.lean_code.replace("pyRange (3", "pyRange (4"), "certificate", "body")
    return count


def lists(s):
    count = 0
    for mode, source, changes in LISTS:
        info, result = s.strict_candidate(source.encode())
        assert result is not None, info
        cert, code, ir = info["certificate"], result.lean_code, info["trace"]["frontend"]
        assert info["rule"] == "lists" and info["mode"] == mode, info
        assert (["allocation-unobserved"] in cert["facts"]) == (" = [" in source)
        assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
        other, again = s.strict_candidate(rename(source).encode())
        assert again is not None, other
        assert other["proved"]["function"] == info["proved"]["function"] and other["certificate"] == cert
        assert again.lean_code != code
        for old, new in changes:
            assert old in code, (old, code)
            refused(s, ir, cert, code.replace(old, new, 1), "emitted")
            count += 1
        for i in range(len(cert["facts"])):
            refused(s, ir, {**cert, "facts": cert["facts"][:i] + cert["facts"][i + 1:]}, code, "certificate", "facts")
        if cert["reads"]:
            refused(s, ir, {**cert, "reads": cert["reads"][1:]}, code, "certificate", "reads")
        if cert["writes"]:
            refused(s, ir, {**cert, "writes": cert["writes"][1:]}, code, "certificate", "writes")
            refused(s, ir, {**cert, "mode": "value"}, code, "certificate", "observable-state-requires-heap")
        refused(s, ir, {**cert, "body": cert["body"].replace("v0", "v1")}, code, "certificate", "body")
    for source, reason, part in KEPT_OUT:
        info, result = s.strict_candidate(source.encode())
        assert result is None and info["reason"] == reason, (source, info)
        assert part in info.get("detail", "") + str(info.get("error")), (source, info)
    for params, body, forged in FAILING:
        source = f"def f({params}) -> int:\n    {body}\n"
        info, result = s.strict_candidate(source.encode())
        assert result is None, (source, info)
        made = s.translate(source)
        facts = [["exact-int", 0], ["exact-int", 1]]
        for more in ([], [["builtin-range"]], [["builtin-len"], ["allocation-unobserved"]]):
            verdict = s.certify(s.to_json_ir(source), dict(
                mode="value", facts=facts + more, reads=[], writes=[], body=forged), made.lean_code or "")
            assert not verdict.get("accepted"), (source, verdict)
    # The proposer is not trusted: a list stored in another, a second name, a loop in heap mode.
    source = "def f(a: list[int], b: list[list[int]]) -> None:\n    b.append(a)\n"
    refused(s, s.to_json_ir(source), dict(
        mode="heap", facts=[["live-int-list", 0], ["live-list-of-int-lists", 1], ["append-succeeds"]], reads=[],
        writes=[[1]], body="v1.append(v0); "), "", "certificate", "unbound-name")
    for source, mode, body, writes in [
            ("def f(n: int) -> int:\n    xs = [n]\n    ys = xs\n    ys.append(1)\n    return len(xs)\n",
             "value", "v1 = [v0]; v2 = v1; v2.append(1); return len(v1); ", []),
            ("def f(xs: list[int], n: int) -> int:\n    for i in xs:\n        n += i\n    xs.append(n)\n    return n\n",
             "heap", "for v2 in v0 [ v1 = (v1 + v2); ]; v0.append(v1); return v1; ", [[0]])]:
        facts = [["exact-int", 0], ["builtin-len"], ["append-succeeds"], ["allocation-unobserved"]] if mode == "value" \
            else [["live-int-list", 0], ["exact-int", 1], ["append-succeeds"]]
        refused(s, s.to_json_ir(source), dict(mode=mode, facts=facts, reads=writes, writes=writes, body=body), "",
                "certificate", "loop-in-heap-mode" if mode == "heap" else "unbound-name")
    return count


def main():
    checks = 0
    strict.file_candidate = lambda session, text, tree, info, reject, *others: reject("unsupported-effects-or-types")
    with Session(mode="run", best_effort=False) as s:
        for source, (mode, facts, reads, writes) in ADMITTED.items():
            info, result = s.strict_candidate(source.encode())
            assert result is not None, info
            assert info["rule"] == "structural"
            assert {k: v for k, v in info["certificate"].items() if k != "body"} == dict(
                mode=mode, facts=facts, reads=reads, writes=writes), info["certificate"]
            assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            # Every name replaced, coherently: the same function without its names, hence the same rule.
            renamed = rename(source)
            other, again = s.strict_candidate(renamed.encode())
            assert again is not None and other["source"] != info["source"], other
            assert other["proved"]["function"] == info["proved"]["function"]
            assert other["certificate"] == info["certificate"]

            ir, cert, code = info["trace"]["frontend"], info["certificate"], result.lean_code
            def changed(**kw):
                return {**copy.deepcopy(cert), **kw}
            # A hypothesis that the function does not need, and each of its own hypotheses withdrawn.
            refused(s, ir, changed(facts=facts + [["at-least-edges", 0, 9]]), code, "certificate", "facts")
            refused(s, ir, changed(facts=facts + [["positive", 0]]), code, "certificate", "unknown fact")
            for i in range(len(facts)):
                refused(s, ir, changed(facts=facts[:i] + facts[i + 1:]), code, "certificate", "facts")
            if writes:
                refused(s, ir, changed(mode="value"), code, "certificate", "observable-state-requires-heap")
                refused(s, ir, changed(mode="value", writes=[]), code, "certificate", "writes")
                refused(s, ir, changed(writes=writes[1:]), code, "certificate", "writes")
            if reads:
                refused(s, ir, changed(reads=reads[1:]), code, "certificate", "reads")
            # Another reading of the source than the one of the IR.
            refused(s, ir, changed(body=cert["body"].replace("v0", "v1").replace("7", "8")), code, "certificate", "body")
            # The right certificate with the Lean of another function, or Lean that does not elaborate.
            broken = code.replace("+ₚ", "-ₚ", 1) if "+ₚ" in code else code.replace("*ₚ", "+ₚ", 1)
            if broken != code:
                refused(s, ir, cert, broken, "emitted", "not the function of the source")
            refused(s, ir, cert, code.replace(f"def {info['name']} ", "def another ", 1), "emitted")
            refused(s, ir, cert, code + "\nexample : 1 = 2 := rfl\n", "emitted")
            checks += 1

        # An operator changed in the IR and in the Lean: only the reading of CPython's tree tells.
        source = next(k for k in ADMITTED if k.startswith("def poly"))
        info, result = s.strict_candidate(source.encode())
        ir = copy.deepcopy(info["trace"]["frontend"])
        ir["body"][0]["body"][0]["value"]["op"] = "add"
        code = result.lean_code.replace("n *ₚ n -ₚ", "n *ₚ n +ₚ")
        assert code != result.lean_code
        refused(s, ir, info["certificate"], code, "certificate", "body")

        # The value translation of a function that writes: the theorem fails even with a heap certificate.
        source = next(k for k in ADMITTED if k.startswith("def two"))
        info, result = s.strict_candidate(source.encode())
        value = s.translate(source, target="command", mode="run", best_effort=False, heap=False)
        if value.ok:
            refused(s, info["trace"]["frontend"], info["certificate"], value.lean_code, "emitted")
        # One of the two appends removed, then their order changed.
        lines = result.lean_code.split("\n")
        at = [i for i, line in enumerate(lines) if "modifyRefM" in line]
        assert len(at) == 2
        dropped = lines[:at[0]] + lines[at[0] + 1:]
        swapped = list(lines)
        swapped[at[0]], swapped[at[1]] = lines[at[1]], lines[at[0]]
        for bad in (dropped, swapped):
            refused(s, info["trace"]["frontend"], info["certificate"], "\n".join(bad), "emitted", "not the function")
        # `sorry` and an axiom do not count as a proof of the emitted definition.
        refused(s, info["trace"]["frontend"], info["certificate"],
                re.sub(r"def two := .*?\n\nend ", "axiom two : PastaLean.Ref (List Int) → PastaLean.Ref (List Int) → "
                       "Int → PastaLean.HeapM Val Int\n\nend ", result.lean_code, flags=re.S), "emitted")

        changed = flows(s)
        told = lists(s)

        # The proposer is not trusted: the backend reads the IR and refuses by itself.
        pure = dict(mode="value", facts=[["exact-int", 0]], reads=[], writes=[])
        for source in OUTSIDE:
            info, result = candidate(s, source.encode("utf-8"))
            assert result is None and info["status"] == "refused", (source, info)
            if "ud800" in source:  # a lone surrogate does not survive in JSON: only the proposer sees it
                continue
            refused(s, s.to_json_ir(source), pure, "", "function")
    try:
        propose(ast.parse("def f(x: int) -> int:\n    return 2 ** x").body[0])
        raise AssertionError("power accepted")
    except Outside:
        pass
    print(f"strict rules passed: {checks} functions and their renamed variants; "
          f"{len(FLOW)} with branches or loops, {changed} wrong translations of them; "
          f"{len(LISTS)} with lists, {told} wrong translations of them, {len(KEPT_OUT)} refused; "
          f"{len(FAILING)} operations that raise refused; "
          f"{len(PATHS)} paths and {len(OUTSIDE)} forms refused")


if __name__ == "__main__":
    main()
