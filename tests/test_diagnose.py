"""The report on every obstacle (`src/diagnose.py`) agrees with the selector, and names what stops a function.

With a backend; `--text` checks the part that needs none."""
import ast
import copy
import random
import sys

from pastalean import diagnose as d
from pastalean.diagnose import RULES, Walk, diagnose, functions_of, stops, takes
import test_strict_rules as rules
import test_strict_shelves as shelves

#: Source, and what the report must say: (phase, code, line) for all rules or for the nearest one.
CASES = [
    # The body is read whatever the annotations are, and after each obstacle.
    ("def f(xs: list[float], ys) -> float:\n    t = 0\n    for x in xs:\n        t += x % 2\n    ys.sort()\n    return t / 2\n",
     {("annotation", "annotation-unsupported", 1), ("annotation", "annotation-missing", 1),
      ("annotation", "result-annotation-unsupported", 1), ("law", "operator-%", 4), ("law", "method-sort", 5),
      ("law", "operator-/", 6)}),
    ("def f(n: int) -> int:\n    try:\n        n = n // 2\n    except ValueError:\n        raise\n    return g(n) + h.x\n",
     {("statement", "try", 2), ("law", "operator-//", 3), ("statement", "raise", 5),
      ("missing fact", "unknown-function", 6), ("missing fact", "unbound-name", 6), ("law", "attribute-read", 6)}),
    ("def f(xs: list[int], n: int) -> None:\n    for i in range(n):\n        xs.append(i)\n    xs[0] = xs.pop()\n",
     {("effect", "loop-in-heap-mode", 2), ("effect", "item-write", 4), ("law", "method-pop", 4)}),
    ("def f(n: int) -> int:\n    xs = [n]\n    ys = xs\n    return len(ys)\n", {("effect", "list-second-name", 3)}),
    ("def f(n: int) -> int:\n    def g():\n        nonlocal n\n        n = 1\n    g()\n    return n\n",
     {("file structure", "nested-function", 2), ("missing fact", "called-variable", 5)}),
    ("def f(n: int) -> int:\n    for i in range(n):\n        for j in range(n):\n            return 1\n    return 0\n",
     {("certificate", "nested-loop", 3), ("certificate", "return-in-loop", 4)}),
    ("def f(n: int) -> int:\n    if n > 0:\n        c = 1\n    return c\n", {("certificate", "bound-on-some-paths", 4)}),
]
FILES = [
    ("def f(n: int) -> int:\n    return n\n\ndef g(n: int) -> int:\n    return f(n) % 2\n", {"several-functions"}),
    ("import math\nX = 1\nclass A:\n    def m(self):\n        return 1\n", {"import", "statement-of-module", "class", "no-function"}),
    ("def f(n: int) -> int:\n    return n\ndef f(n: int) -> int:\n    return n\n", {"several-functions", "defined-twice"}),
    ("def f(:\n", {"invalid-source"}),
]
#: Source, and the types that would let the body pass, for each annotation that no rule has.
OTHERWISE = [
    ("def f(xs, n: int) -> int:\n    xs.append(n)\n    return len(xs)\n", {"xs": ["list[int]"]}),
    ("def f(a: float, b: float) -> int:\n    return a * b\n", {"a": ["int"], "b": ["int"]}),
    ("def f(r: list) -> int:\n    return len(r[0]) - len(r)\n", {"r": ["list[list[int]]"]}),
    ("def f(a: float):\n    return a % 2\n", {"a": [], None: []}),
]


def sources():
    """The programs of the strict tests: admitted, refused by the selector and refused by the backend."""
    yield from rules.ADMITTED
    yield from (f[0] for f in rules.FLOW)
    yield from (x[1] for x in rules.LISTS)
    yield from (x[0] for x in rules.KEPT_OUT)
    yield from (f"def f({a}) -> int:\n    {b}\n" for a, b, _ in rules.FAILING)
    yield from rules.PATHS
    yield from rules.OUTSIDE
    yield from (x[0] for x in shelves.ADMITTED)
    yield from (x[0] for x in shelves.KEPT_OUT)


def agrees(fn, functions):
    """For each rule: it takes the function exactly when the walk has met no obstacle of the selector."""
    for rule in RULES:
        found = [o for o in Walk(fn, rule, functions, set()).run() if o[5] == "selector"]
        assert (takes(rule, fn) is None) == (not found), (rule, takes(rule, fn), found, ast.unparse(fn))
    return len(RULES)


PIECES = [ast.parse(x, mode="eval").body for x in [
    "1", "-1", "True", "'a'", "x", "x[0]", "x[-1]", "x['a']", "len(x)", "x + 1", "x // 2", "x < 2", "not x", "[1]", "[x]",
    "(1, x)", "f(x)", "x.append(1)", "g", "None", "range(3)", "len(len(x))", "x[0][0]", "x is x", "'a' in x", "x[1:]",
    "[i for i in x]", "x.a", "lambda: x", "print(x)"]]
LINES = ast.parse("""
pass
x.append(1)
x[0].append(x)
x = 1
y = [1]
y = x
z: int = 1
z: list[int] = [x]
z: str = 'a'
z: int
x += 1
x %= 2
x += [1]
x[0] = 1
del x[0]
x['a'] = y
'text'
f(x)
i, j = 0, 1
i, j = j, i
i = j = 1
raise ValueError('a')
for i in range(3): x += 1
for i in x: x.append(i)
while x > 0: x -= 1
if x: pass
if x > 1: y = 1
assert x
try: x = 1
except E: x = 2
""").body + ast.parse("def f():\n    return 1\n    return\n    return x\n").body[0].body


def changed(fn, rand):
    """`fn` with one to three pieces at random in it."""
    fn = copy.deepcopy(fn)

    def filled(piece):
        piece = copy.deepcopy(piece)
        names = [n.id for n in ast.walk(fn) if isinstance(n, ast.Name)] + [a.arg for a in fn.args.args] + ["x"]
        for n in ast.walk(piece):
            if isinstance(n, ast.Name) and n.id == "x":
                n.id = rand.choice(names)
        return piece
    for _ in range(rand.choice([1, 1, 2, 3])):
        k = rand.random()
        if k < 0.5:
            places = [(p, f, i) for p in ast.walk(fn) for f, v in ast.iter_fields(p)
                      for i, e in (enumerate(v) if isinstance(v, list) else [(None, v)])
                      if isinstance(e, ast.expr) and f not in ("annotation", "returns")
                      and not isinstance(getattr(e, "ctx", None), (ast.Store, ast.Del))]
            if not places:
                continue
            p, f, i = rand.choice(places)
            if i is None:
                setattr(p, f, filled(rand.choice(PIECES)))
            else:
                getattr(p, f)[i] = filled(rand.choice(PIECES))
        elif k < 0.85:
            blocks = [b for p in ast.walk(fn) for f in ("body", "orelse")
                      if isinstance(b := getattr(p, f, None), list) and b and isinstance(b[0], ast.stmt)]
            b = rand.choice(blocks)
            i = rand.randrange(len(b) + 1)
            if rand.random() < 0.3 and len(b) > 1:
                del b[i - 1]
            else:
                b.insert(i, filled(rand.choice(LINES)))
        else:
            note = ast.parse(rand.choice([*d.KINDS, *d.RESULTS, "float"]), mode="eval").body
            args = [*fn.args.args, None]
            a = rand.choice(args)
            if a is None:
                fn.returns = note
            else:
                a.annotation = note
    return ast.parse(ast.unparse(ast.fix_missing_locations(fn))).body[0]


def text():
    for source, expected in CASES:
        report = diagnose(source)
        f = report["functions"][0]
        near = {(o["phase"], o["code"], o["span"][0]) for o in f["obstacles"]
                if set(o["rules"]) == set(RULES) or f["nearest"]["rule"] in o["rules"] or "lists" in o["rules"]}
        assert expected <= near, (source, expected - near, near)
        assert all(o["phase"] in d.PHASES and o["says"] and len(o["span"]) == 4 for o in f["obstacles"])
    for source, expected in FILES:
        assert {o["code"] for o in diagnose(source)["module"]} == expected, source
    assert [f["name"] for f in diagnose(FILES[1][0])["functions"]] == ["A.m"]
    for source, expected in OTHERWISE:
        said = {x["name"]: [t for t, ok in x["would_pass"].items() if ok]
                for x in diagnose(source)["functions"][0]["counterfactual"] if x["what"] != "all"}
        assert said.items() >= expected.items(), (source, said)
    # A report does not depend on the names, and says nothing of a function that a rule takes but the other rules.
    count, base = 0, []
    for source in sources():
        for _, fn, _ in functions_of(ast.parse(source)):
            base.append(fn)
            count += agrees(fn, {fn.name: fn})
    rand = random.Random(20)
    taken = 0
    for _ in range(12000):
        try:
            fn = changed(rand.choice(base), rand)
        except SyntaxError:
            continue
        count += agrees(fn, {fn.name: fn})
        taken += any(takes(r, fn) is None for r in RULES)
    assert taken > 300, taken
    return count


#: Files whose inner functions lack a type: no rule reads them, and each place is named.
G = "def g(a, b):\n    a.append(b)\n    return a\n\n\n"
UNTYPED = [
    (G + "def f(xs: list[int]) -> int:\n    g(xs, 1)\n    return len(xs)\n", ["f@7:4/0", "f@7:4/1"]),
    (G + "def f(xs: list[int]) -> int:\n    return len(g(xs, 1))\n", ["f@7:15/0", "f@7:15/1"]),
    ("def g(a: float, b) -> int:\n    return b\n\n\ndef f(n: int) -> int:\n    return g(n, n)\n", ["f@6:11/1"]),
]


def calls():
    """Files of several functions: the answer on the file, and on each function."""
    from test_strict_calls import ADMITTED, KEPT_OUT
    count = 0
    for source, places in UNTYPED:
        said = diagnose(source)["calls"]
        assert not said["taken"] and [o["id"] for o in said["obligations"] if not o["declared"]] == places, said
        assert all(place in said["why"] for place in places) and all(said["functions"].values()), said
        count += 1
    for source in [a[0] for a in ADMITTED] + [k[0] for k in KEPT_OUT]:
        report = diagnose(source)
        said = report["calls"]
        if said is None or any(o["code"] != "several-functions" for o in report["module"]):
            continue
        clear = all(why is None for why in said["functions"].values())
        assert said["taken"] == clear or clear and said["why"].startswith("entry-not-unique") \
            or said["why"] == "recursion", (source, said)
        assert not said["taken"] or said["entry"] and all(o["conclusion"] for o in said["obligations"])
        count += 1
    return count


def with_backend():
    """What the selector admits has no obstacle; what it refuses has one for each rule that it tried."""
    from pastalean import Session
    admitted = refused = 0
    with Session(mode="run", best_effort=False) as s:
        for source in sources():
            report = diagnose(source, s)
            f = report["functions"][0]
            if report["selector"]["status"] == "candidate":
                admitted += 1
                rule = report["selector"]["rule"]
                if rule in ("calls", "blocks"):
                    assert report["calls"]["taken"] and report["calls"]["rule"] == rule, source
                    continue
                rule = rule if rule in RULES else "straight"
                assert not report["module"] and not stops(f["obstacles"], rule), (source, f["obstacles"])
                continue
            refused += 1
            if not report["module"]:
                stopped = [r for r in RULES if stops(f["obstacles"], r)]
                rule = report["selector"].get("rule")  # the one whose certificate the backend refused
                tried = RULES if rule is None else [rule if rule in RULES else "straight"]
                assert set(tried) <= set(stopped), (source, report["selector"], stopped)
    return admitted, refused


if __name__ == "__main__":
    print(f"the report agrees with the rules on {text()} readings of a function"
          f" and on {calls()} files of several functions")
    if "--text" not in sys.argv:
        print("with the backend: {} admitted without obstacle, {} refused with one for each rule".format(*with_backend()))
