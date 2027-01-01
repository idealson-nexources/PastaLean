"""Functions of one file that call each other (`PastaLean/PyVerify/Strict/Calls.lean`), and the facts that say the types
of the arguments of their inner calls (`docs/facts.md`).

Needs a backend. `CPYTHON` is the interpreter that the emitted programs are compared with."""
import ast
import copy
import json
import os
import random
import re
import subprocess
import sys

from pastalean import Session
from pastalean.backend.lean import run_program
from pastalean.calls import propose
from pastalean.strict import Outside, digest
from bounded import watch
from test_strict_rules import refused


def rename(source):
    """Every name of the file replaced, coherently."""
    tree = ast.parse(source)
    names = {n.name for n in tree.body} | {n.arg for n in ast.walk(tree) if isinstance(n, ast.arg)} \
        | {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
    return re.sub(r"\b(" + "|".join(names) + r")\b", lambda m: "new_" + m[1], source)


CPYTHON = os.environ.get("CPYTHON", sys.executable)

PUSH = "def push(xs: list[int], v: int) -> list[int]:\n    xs.append(v)\n    return xs\n\n"
SIZE = "def size(xs: list[int], v: int) -> int:\n    xs.append(v)\n    return len(xs)\n\n"
NOTE = "def note(xs: list[int]) -> None:\n    xs.append(len(xs))\n\n"

#: Source, calls (named objects, then the arguments), changes of the emitted Lean to refuse.
ADMITTED = [
    # The list comes back: the same one. `len` is read after the inner call.
    (PUSH + "def twice(a: list[int]) -> list[int]:\n    return push(push(a, len(a)), len(a) * 10)\n",
     [("a=[]", "a"), ("a=[4,5]", "a")],
     [("(← push a", "(← push (← PastaLean.allocM [])"), ("*ₚ (10", "*ₚ (11"), ("return xs", "PastaLean.allocM []")]),
    # The place is found before the argument, whose call writes in the same list.
    (SIZE + "def grow(r: list[list[int]], k: int) -> int:\n    r[k].append(size(r[0], k) - r[k][-1])\n    return len(r[k])\n",
     [("a=[1];r=[a,a]", "r, 1"), ("a=[1];b=[2];r=[a,b]", "r, -1"), ("a=[1];r=[a]", "r, 3"), ("a=[];r=[a,[]]", "r, 1"), ("r=[]", "r, 0")],
     [("size (← PastaLean.listRefAtM r (0 : Int))", "size (← PastaLean.listRefAtM r k)"), ("(-1 : Int)", "(0 : Int)")]),
    # Two lists that may be one; results in variables; a call whose result is dropped.
    (SIZE + "def both(a: list[int], b: list[int], n: int) -> int:\n    x = size(a, n - len(b))\n    y = size(b, x)\n"
     "    size(a, 0)\n    return x * y + b[-1]\n",
     [("a=[];b=[7]", "a, b, 4"), ("a=[1]", "a, a, 4")],
     [("size b x", "size a x"), ("size b x", "size b n"), ("let _ ← size a (0 : Int)", "pure ()"), ("x *ₚ y", "x *ₚ x")]),
    # A second name, a list made here, a function without result, one that calls another one, defined after its caller.
    ("def run(a: list[int], n: int) -> list[int]:\n    b = a\n    b.append(n)\n    note(b)\n    t = [n, len(a)]\n    t = push(t, a[0])\n"
     "    n += size(t, -n)\n    b = t\n    b.append(n)\n    return b\n\n" + NOTE + PUSH + SIZE,
     [("a=[]", "a, 3"), ("a=[2]", "a, 3")],
     [("let _ ← note b\n", ""), ("let mut b := a", "let mut b := (← PastaLean.allocM [])"), ("b := t", "pure ()")]),
    # What was written before the exception is there: an index in the second argument, then in a callee, then a `raise`.
    (PUSH + "def pick(xs: list[int], k: int) -> int:\n    push(xs, k)\n    return xs[k]\n\n"
     "def late(a: list[int], b: list[int]) -> None:\n    push(push(a, 1), pick(b, a[1]))\n    raise ValueError('no \"é\"')\n",
     [("a=[];b=[]", "a, b"), ("a=[5];b=[]", "a, b"), ("a=[5];b=[1]", "a, b"), ("a=[5]", "a, a")],
     [("Raise \"ValueError\"", "Raise \"IndexError\""), ("push xs k", "push xs (0 : Int)")]),
    # A list of lists is handed on.
    ("def first(r: list[list[int]]) -> list[int]:\n    return r[0]\n\n" + PUSH
     + "def hand(r: list[list[int]]) -> int:\n    push(first(r), len(r))\n    return len(first(r)) + first(r)[0]\n",
     [("a=[];r=[a]", "r"), ("a=[3];r=[a,a]", "r"), ("r=[]", "r")],
     [("push (← first r)", "push (← PastaLean.listRefAtM r (-1 : Int))")]),
    ("# A comment.\ndef one() -> int:\n    # Another.\n    return 1\n\ndef sums(n: int) -> int:\n    pass\n    return one() + n - one()\n",
     [("", "3")], [("+ₚ n", "-ₚ n"), ("(1 : Int)", "(2 : Int)")]),
    # One that touches no list, among others that do.
    ("def add(n: int, k: int) -> int:\n    return n * 2 + k\n\n" + SIZE
     + "def mixed(a: list[int]) -> int:\n    a.append(add(size(a, 5), len(a)))\n    return add(a[-1], a[0])\n",
     [("a=[]", "a"), ("a=[1,2]", "a")], [("n *ₚ (2 : Int)", "n *ₚ (3 : Int)"), ("+ₚ k", "-ₚ k")]),
]

#: A loop over a list whose body appends, in a function alone. The list may be the one that is written: Python then goes on
#: over what was added.
LOOPS = [
    ("def put(xs: list[int], ys: list[int]) -> None:\n    for x in xs:\n        ys.append(x + 1)\n",
     [("a=[1,2];b=[7]", "a, b"), ("a=[];b=[7]", "a, b"), ("a=[]", "a, a")],
     [("x_1 := xs", "x_1 := ys"), ("(x +ₚ (1 : Int))", "(x +ₚ (2 : Int))"), ("p'_hc_at_x_1 + 1", "p'_hc_at_x_1 + 2"),
      (": Nat := 0", ": Nat := 1"),
      # The length of the list is the one before the first turn: wrong when both are one list.
      ("PastaLean.iterStepM p'_hc_of_x_1 p'_hc_size_x_1 p'_hc_at_x_1",
       "(if p'_hc_at_x_1 < p'_hc_size_x_1 then PastaLean.iterStepM p'_hc_of_x_1 p'_hc_size_x_1 p'_hc_at_x_1 else pure none)")]),
    # The list grows during the loop, until an item is missing: 3 turns for a list of one item.
    ("def chase(xs: list[int], next: list[int]) -> None:\n    for x in xs:\n        xs.append(next[x])\n",
     [("a=[0];b=[1,2]", "a, b"), ("a=[0];b=[1,-3]", "a, b"), ("a=[-3]", "a, a"), ("a=[5];b=[]", "a, b")],
     [("getItemM next x", "getItemM next (0 : Int)"), ("modifyRefM p'_hc_r_1", "modifyRefM next")]),
    # A list made here, two loops with one target, two appends in a turn, a loop after a write.
    ("def fold(xs: list[int], k: int) -> int:\n    ys = [k]\n    xs.append(k)\n    for x in xs:\n        # The last one.\n"
     "        ys.append(ys[-1] + x)\n        ys.append(len(ys) * xs[0])\n    for x in ys:\n        xs.append(x)\n    return len(xs)\n",
     [("a=[1,2]", "a, 3"), ("a=[]", "a, -1")],
     [("(-1 : Int)", "(0 : Int)"), ("x_2 := ys", "x_2 := xs")]),
]

#: Near ones, refused: source, reason, a part of the detail or of the backend's answer. `blocks`: this rule refuses, for the
#: reason that comes after, and the rule `blocks` takes it.
KEPT_OUT = [
    ("def f(n: int) -> int:\n    return g(n)\n\ndef g(n: int) -> int:\n    return f(n)\n", "entry-not-unique", ""),
    ("def h(n: int) -> int:\n    return f(n)\n\ndef f(n: int) -> int:\n    return g(n)\n\ndef g(n: int) -> int:\n    return f(n)\n",
     "unsupported-effects-or-types", "recursion"),
    ("def g(n: int) -> int:\n    return n\n\ndef f(n: int) -> int:\n    return f(n) + g(n)\n", "unsupported-effects-or-types", "recursion"),
    (NOTE + "def f(a: list[int]) -> None:\n    note(a)\n\nnote = f\n", "single-function-required", ""),
    (NOTE + "import os\ndef f(a: list[int]) -> None:\n    note(a)\n", "single-function-required", ""),
    (NOTE + NOTE + "def f(a: list[int]) -> None:\n    note(a)\n", "unsupported-effects-or-types", "defined twice"),
    ("@staticmethod\n" + NOTE + "def f(a: list[int]) -> None:\n    note(a)\n", "unsupported-effects-or-types", "signature"),
    ("def g(n: int = 1) -> int:\n    return n\n\ndef f(n: int) -> int:\n    return g(n)\n", "unsupported-effects-or-types", "signature"),
    ("def g(n: int) -> int:\n    return n\n\ndef f(n: int) -> int:\n    return g(n=n)\n", "unsupported-effects-or-types", "Call"),
    ("def g(n: int) -> int:\n    return n\n\ndef f(n: int) -> int:\n    return g(n, n)\n", "unsupported-effects-or-types", "number of arguments"),
    ("def g(n: int) -> int:\n    return n\n\ndef f(g: int) -> int:\n    return g(g)\n", "", ""),
    ("def g(n: int) -> int:\n    return n\n\ndef f(n: int) -> int:\n    g = n\n    return g(n)\n", "unsupported-effects-or-types", "target"),
    ("def g(n: int) -> int:\n    global f\n    return n\n\ndef f(n: int) -> int:\n    return g(n)\n", "unsupported-effects-or-types", "Global"),
    # A function that takes the place of the built-in names, for those that are defined after it.
    ("def __builtins__(a: list[int]) -> int:\n    return 1\n\ndef f(a: list[int]) -> int:\n    return len(a)\n", "unsupported-effects-or-types", "name-capture"),
    ("__builtins__ = {}\n\ndef f(a: list[int]) -> int:\n    return len(a)\n", "single-function-required", ""),
    ("def g(len: int) -> int:\n    return len\n\ndef f(n: int) -> int:\n    return g(n)\n", "unsupported-effects-or-types", "name-capture"),
    # The type of an argument: what the annotation of the callee wishes is not what is given.
    (NOTE + "def f(n: int) -> None:\n    note(n)\n", "argument-type-unjustified", "f@5:4/0: live-int-list"),
    (PUSH + "def f(a: list[int]) -> list[int]:\n    return push(a, a)\n", "argument-type-unjustified", "f@6:11/1: exact-int"),
    (PUSH + "def f(r: list[list[int]]) -> list[int]:\n    return push(r, 1)\n", "argument-type-unjustified", "f@6:11/0"),
    (PUSH + "def f(a: list[int]) -> int:\n    return push(a, 1)\n", "unsupported-effects-or-types", "Return"),
    (NOTE + "def f(a: list[int]) -> int:\n    return note(a)\n", "", ""),
    (NOTE + "def f(a: list[int]) -> None:\n    x = note(a)\n", "unsupported-effects-or-types", ""),
    # Nothing says that a loop ends: it calls nothing, and nothing calls it.
    (NOTE + "def f(a: list[int], b: list[int]) -> None:\n    for x in a:\n        b.append(x)\n    note(b)\n",
     "unsupported-effects-or-types", "loop-with-calls"),
    (LOOPS[0][0] + "\ndef f(a: list[int], b: list[int]) -> None:\n    put(a, b)\n", "unsupported-effects-or-types", "call-of-a-loop"),
    ("def f(a: list[int], b: list[int]) -> None:\n    for x in a:\n        b.append(x)\n    b.append(x)\n",
     "unsupported-effects-or-types", "unbound name x"),
    ("def f(a: list[int], x: int) -> None:\n    for x in a:\n        a.append(x)\n", "blocks", "target"),
    ("def f(a: list[int], b: list[int]) -> None:\n    for x in a:\n        for y in b:\n            b.append(x)\n",
     "blocks", "loop"),
    ("def f(a: list[int], b: list[int]) -> None:\n    for x in a:\n        b.append(x)\n    else:\n        b.append(1)\n", "blocks", "For"),
    ("def f(a: list[int], b: list[int]) -> None:\n    n = 0\n    for x in a:\n        b.append(n)\n        n += 1\n",
     "blocks", "in a loop: AugAssign"),
    ("def f(a: list[int], b: list[int]) -> None:\n    for x in [1, 2]:\n        b.append(x)\n", "", ""),
    # Outside of this fragment.
    (NOTE + "def f(a: list[int], n: int) -> None:\n    if n > 0:\n        note(a)\n", "blocks", "If"),
    (NOTE + "def f(a: list[int], n: int) -> None:\n    for i in range(n):\n        note(a)\n", "blocks", "For"),
    (NOTE + "def f(a: list[int], r: list[list[int]]) -> None:\n    note(a)\n    r.append(a)\n", "unsupported-effects-or-types", "name-or-type"),
    (NOTE + "def f(a: list[int]) -> int:\n    note(a)\n    return a[0] // a[1]\n", "blocks", "BinOp"),
    (NOTE + "def f(a: list[int]) -> int:\n    note(a)\n    return a.pop()\n", "blocks", "Call"),
    (NOTE + "def f(a: list[int]) -> None:\n    b = [a]\n    note(b)\n", "unsupported-effects-or-types", "name-or-type"),
    (NOTE + "def f(a: list[int]) -> int:\n    note(a)\n", "unsupported-effects-or-types", "end-without-return"),
]


def in_python(source, calls):
    """What CPython says: the result, or the exception, and what every named list holds then."""
    lines = [source, """
def show_(f, names, args):
    try:
        x = f(*args)
        if type(x) is list:
            x = next((n for n, v in names if v is x), "new") + repr(x)
    except (IndexError, OverflowError, ValueError, ZeroDivisionError) as e:
        x = f"{type(e).__name__} {e}"
    print(x, *(repr(v) for _, v in names))
"""]
    for name, made, args in calls:
        lines.append(made or "pass")
        names = [m.split("=")[0] for m in made.split(";") if m]
        lines.append(f"show_({name}, [{', '.join(f'({n!r}, {n})' for n in names)}], [{args}])")
    run = subprocess.run([CPYTHON, "-c", "\n".join(lines)], capture_output=True, text=True, encoding="utf-8", timeout=20)
    assert not run.stderr, (source, run.stderr)
    return run.stdout


SHOWN = """
class Shown (α : Type) where shown : α → List (String × Ref (List Int)) → HeapM Val String
instance : Shown Unit := ⟨fun _ _ => pure "None"⟩
instance : Shown Int := ⟨fun n _ => pure (toString n)⟩
instance : Shown Bool := ⟨fun b _ => pure (if b then "True" else "False")⟩
instance : Shown (Ref (List Int)) := ⟨fun r names => do
  return ((names.find? (·.2.same r)).map (·.1)).getD "new" ++ toString (← readRef r)⟩
def show_ (p : HeapM Val String) : IO Unit := match p.run ⟨fun _ => none, 0, fun _ _ => rfl⟩ with
  | .ok s _ => IO.println s | .error e _ => IO.println s!"!{e.kind}"
"""


def in_lean(code, calls):
    """The body of a `main` for the emitted program, and its definitions. A list of truth values has a name with `on`, a list of
    lists one with `r` when it is empty."""
    lines = []
    for name, made, args in calls:
        heap, flat, shown = ["do"], [], []
        for m in filter(None, made.split(";")):
            n, value = m.split("=")
            node = ast.parse(value, mode="eval").body
            if n.startswith("on"):
                items = ", ".join(str(e.value).lower() for e in node.elts)
                heap.append(f"    let {n} : Ref (List Bool) ← alloc [{items}]")
                shown.append((n, "flags"))
            elif any(isinstance(e, (ast.Name, ast.List)) for e in node.elts):
                inner = []
                for e in node.elts:
                    if isinstance(e, ast.List):
                        heap.append(f"    let z{len(heap)} : Ref (List Int) ← alloc {ast.unparse(e)}")
                        inner.append(f"z{len(heap) - 1}")
                    else:
                        inner.append(e.id)
                heap.append(f"    let {n} : Ref (List (Ref (List Int))) ← alloc [{', '.join(inner)}]")
                shown.append((n, "rows"))
            elif n.startswith("r"):
                heap.append(f"    let {n} : Ref (List (Ref (List Int))) ← alloc []")
                shown.append((n, "rows"))
            else:
                heap.append(f"    let {n} : Ref (List Int) ← alloc {ast.unparse(node)}")
                flat.append(n)
                shown.append((n, "ints"))
        args = " ".join(f"({a})" if "-" in a else a for a in args.replace(" ", "").split(",") if a)
        names = ", ".join(f'("{n}", {n})' for n in flat)
        heap.append(f"    let mut out ← tryCatch (do Shown.shown (← {name} {args}) [{names}]) fun e => return s!\"{{e.kind}} {{e.msg}}\"")
        for n, kind in shown:
            heap.append(f"    out := out ++ \" \" ++ toString (← readRef {n})" if kind == "ints" else
                        f"    out := out ++ \" \" ++ toString ((← readRef {n}).map fun b => if b then \"True\" else \"False\")" if kind == "flags" else
                        f"    out := out ++ \" \" ++ toString (← (← readRef {n}).mapM fun q => readRef q)")
        heap.append("    return out")
        lines.append("  show_ (" + "\n".join(heap) + " : HeapM Val String)")
    head, _ = code.rsplit("end PastaLean.User.Root", 1)
    if "inductive Val" not in code:  # No list at all: the functions are values.
        lines = [f"  IO.println ({name} {' '.join(f'({a})' for a in args.split(',') if a.strip())} : Int)" for name, _, args in calls]
        return head + "def main_ : IO Unit := do\n" + "\n".join(lines) + "\nend PastaLean.User.Root\n"
    shown = SHOWN
    if "Storable Val (List Int)" not in code:  # Cells, and no list among them.
        shown = re.sub(r"instance : Shown \(Ref .*?(?=\ndef show_)", "", SHOWN, flags=re.S)
    return head + shown + "def main_ : IO Unit := do\n" + "\n".join(lines) + "\nend PastaLean.User.Root\n"


def sample(info):
    """What the answer says of the premises together; then the call of its model, `sampleHeap`, to run in Python and in Lean."""
    known = info["proved"]["hypotheses"]
    assert known["theorems"] == (["table_good", "inner_arguments"] if known["plain"]["computed"] else []), known
    assert known["consistency"]["proved"] and known["consistency"]["theorem"] and known["model"]["heap"], known
    assert known["fidelity"]["proved"] is False, known
    assert known["proof"]["proved"] == [p["theorem"] for p in info["proved"]["premises"] if p["proved"]], known
    lists = {"live-int-list": "p", "live-list-of-int-lists": "r", "live-list-of-bools": "on"}
    args = [lists.get(k) or {"exact-int": "3", "exact-bool": "True"}[k] for k, *at in info["certificate"]["facts"] if at]
    made = ["p=[5]"] * ("p" in args or "r" in args) + ["r=[p]"] * ("r" in args) + ["on=[True]"] * ("on" in args)
    return info["certificate"]["entry"], ";".join(made), ",".join(args)


def compared(programs):
    """Runs emitted programs, each with its calls, in one file of Lean, against CPython."""
    head, texts, mains, said = None, [], [], []
    for i, (source, code, calls) in enumerate(programs):
        text = in_lean(code, calls)
        head, body = text.split("namespace PastaLean.User.Root", 1)
        texts.append(("namespace PastaLean.User.Root" + body).replace("PastaLean.User.Root", f"PastaLean.User.R{i}"))
        mains.append(f"  PastaLean.User.R{i}.main_")
        said.append(in_python(source, calls))
    run = run_program(head + "\n".join(texts) + "\ndef main : IO Unit := do\n" + "\n".join(mains) + "\n", timeout=240)
    want, got = "".join(said).splitlines(), run.stdout.splitlines()
    if want != got:
        at = next((i for i, (a, b) in enumerate(zip(want, got)) if a != b), min(len(want), len(got)))
        flat = [(s, c) for s, _, cs in programs for c in cs]
        raise AssertionError((flat[at], want[at:at + 1], got[at:at + 1], run.stdout[:900], run.stderr[-900:]))
    return len(want)


class Maker:
    """Files at random in the fragment: the meaning that is proved of the emitted program is compared with Python."""

    def __init__(self, rand):
        self.rand, self.done = rand, []

    def integer(self, env, depth=0):
        k = self.rand.randrange(9 if depth < 3 else 2)
        names = [n for n, t in env.items() if t == "int"]
        if k == 0 or (k == 1 and not names):
            return str(self.rand.randrange(-2, 4))
        if k == 1:
            return self.rand.choice(names)
        if k < 4:
            return f"({self.integer(env, depth + 1)} {self.rand.choice('+-*')} {self.integer(env, depth + 1)})"
        rows = [n for n, t in env.items() if t == "rows"]
        if k == 4 or (k == 5 and not rows):
            return f"len({self.ints(env, depth + 1)})"
        if k == 5:
            return f"len({self.rand.choice(rows)})"
        if k == 6:
            xs = self.ints(env, depth + 1)
            if xs[0] == "[":  # The translator has no item of a list display.
                return self.integer(env, depth + 1)
            return f"{xs}[{self.rand.choice(['0', '-1', '-1', '0', self.integer(env, depth + 2)])}]"
        return self.call(env, "int", depth) or self.integer(env, depth + 1)

    def ints(self, env, depth=0):
        k = self.rand.randrange(5 if depth < 3 else 1)
        names = [n for n, t in env.items() if t == "ints"]
        rows = [n for n, t in env.items() if t == "rows"]
        if k == 1 and rows:
            return f"{self.rand.choice(rows)}[{self.rand.choice(['0', '-1', '1'])}]"
        if k == 2:
            return f"[{', '.join(self.integer(env, depth + 1) for _ in range(self.rand.randrange(1, 4)))}]"
        if k > 2 and (c := self.call(env, "ints", depth)):
            return c
        return self.rand.choice(names) if names else f"[{self.integer(env, 3)}]"

    def place(self, env):
        """Where the translator lets one append: a name or an item."""
        flat, rows = ([n for n, t in env.items() if t == k] for k in ("ints", "rows"))
        if rows and self.rand.randrange(2) or not flat:
            return f"{self.rand.choice(rows)}[{self.rand.choice(['0', '-1', '1'])}]" if rows else None
        return self.rand.choice(flat)

    def call(self, env, result, depth):
        able = [f for f in self.done if f[2] == result and all(t not in ("rows", "flags") or t in env.values() for t in f[1])]
        if not able:
            return None
        name, params, _ = self.rand.choice(able)
        named = {k: [n for n, t in env.items() if t == k] for k in ("rows", "flags")}
        return f"{name}({', '.join(self.integer(env, depth + 1) if t == 'int' else self.ints(env, depth + 1) if t == 'ints' else self.truth(env, depth + 1) if t == 'bool' else self.rand.choice(named[t]) for t in params)})"

    def function(self, name, result):
        kinds = [self.rand.choice(["int", "ints", "ints", "rows"]) for _ in range(self.rand.randrange(1, 4))]
        words = {"int": "int", "ints": "list[int]", "rows": "list[list[int]]", None: "None"}
        env = {f"p{i}": k for i, k in enumerate(kinds)}
        lines = [f"def {name}({', '.join(f'p{i}: {words[k]}' for i, k in enumerate(kinds))}) -> {words[result]}:"]
        for i in range(self.rand.randrange(1, 5)):
            match self.rand.randrange(6):
                case 0:
                    lines.append(f"    x{i} = {self.integer(env)}")
                    env[f"x{i}"] = "int"
                case 1:
                    lines.append(f"    y{i} = {self.ints(env)}")
                    env[f"y{i}"] = "ints"
                case 2 if self.done:
                    if c := self.call(env, self.rand.choice(["int", "ints", None]), 0):
                        lines.append(f"    {c}")
                case 3 if any(t == "int" for t in env.values()):
                    x = self.rand.choice([n for n, t in env.items() if t == "int"])
                    lines.append(f"    {x} {self.rand.choice('+-*')}= {self.integer(env)}")
                case _:
                    if xs := self.place(env):
                        lines.append(f"    {xs}.append({self.integer(env)})")
        lines.append(f"    return {self.integer(env)}" if result == "int" else f"    return {self.ints(env)}" if result == "ints"
                     else self.rand.choice(["    raise ValueError('end')", "    pass"]))
        self.done.append((name, kinds, result))
        return "\n".join(lines)

    def file(self):
        self.done = []
        texts = [self.function(f"f{i}", self.rand.choice(["int", "ints", "ints", None])) for i in range(self.rand.randrange(1, 4))]
        texts.append(self.function("entry", self.rand.choice(["int", "ints", None])))
        self.rand.shuffle(texts)
        kinds, calls = self.done[-1][1], []
        for _ in range(4):
            made, args = ["a=[1,2]", "b=[]", "c=[-1]", *[self.rand.choice(["r=[a,b]", "r=[a,a]", "r=[c,[5]]", "r=[b]"])] * ("rows" in kinds)], []
            for k in kinds:
                args.append(str(self.rand.randrange(-2, 4)) if k == "int" else self.rand.choice("abc") if k == "ints" else "r")
            calls.append((";".join(made), ", ".join(args)))
        return "\n\n".join(texts) + "\n", calls


def list_of_facts(info, status="verified", **changes):
    return dict(schema=1, facts=[{**dict(obligation=o["id"], conclusion=o["conclusion"], source=info["source"], status=status,
                                         certificate="test"), **changes} for o in info["obligations"]])


def facts(s):
    """Three configurations on one source; each fact taken out; false, stale, unknown and equivalent ones."""
    source = ADMITTED[0][0].encode()
    count = 0

    def ask(given, types="facts", reason=None, part=""):
        nonlocal count
        info, result = s.strict_candidate(source, facts=given, types=types)
        assert (result is None) == (reason is not None) and info["reason"] == reason and part in info.get("detail", ""), info
        count += 1
        return info
    info = ask(None, "rules")
    assert [o["by"] for o in info["obligations"]] == ["rule"] * 4
    ids = [o["id"] for o in info["obligations"]]
    # Without facts, and with facts that nobody has verified: every obligation is named, none is met.
    for given in (None, dict(schema=1, facts=[]), list_of_facts(info, "unverified"), list_of_facts(info, "unverified", certificate=None)):
        told = ask(given, reason="argument-type-unjustified", part=ids[0])
        assert all(i in told["detail"] for i in ids) and [o["by"] for o in told["obligations"]] == [None] * 4
    # Verified ones: the same program, and who says what.
    given = list_of_facts(info)
    told = ask(given)
    assert [o["by"] for o in told["obligations"]] == ["fact"] * 4 and told["emitted"] == info["emitted"]
    assert told["proved"] == info["proved"]
    assert ask(list_of_facts(info, certificate={"another": "proof"}))["emitted"] == info["emitted"]
    # One taken out: this obligation, and no other, loses its reason. The rule may still give it.
    for i, name in enumerate(ids):
        less = dict(schema=1, facts=given["facts"][:i] + given["facts"][i + 1:])
        told = ask(less, reason="argument-type-unjustified", part=name)
        assert told["detail"].startswith(name) and ";" not in told["detail"]
        told = ask(less, "rules")
        assert [o["by"] for o in told["obligations"]] == ["rule" if j == i else "fact" for j in range(4)]
    # False ones are refused also where the rule would do.
    for types in ("facts", "rules"):
        for change, part in [(dict(conclusion="exact-str"), "is asked"), (dict(source=digest(b"other")), "another source"),
                             (dict(status="proved"), "status"), (dict(certificate=None), "no certificate"),
                             (dict(obligation="twice@9:9/0"), "no such obligation"),
                             (dict(writes=[]), "unknown field writes"), (dict(kind="write"), "unknown field kind")]:
            wrong = copy.deepcopy(given)
            wrong["facts"][2].update(change)
            ask(wrong, types, "fact-refused", part)
        ask({**given, "schema": 2}, types, "fact-refused", "schema")
        ask({**given, "assumes": []}, types, "fact-refused", "assumes")
    # A comment more, and the facts of the first text say nothing.
    other, result = s.strict_candidate(source + b"# more\n", facts=given)
    assert result is None and other["reason"] == "fact-refused"
    return count + 1


def without_types(source, entry):
    """The file with no annotation but those of its entry."""
    lines = source.splitlines(keepends=True)
    for fn in ast.parse(source).body:
        if fn.name != entry:
            head = f"def {fn.name}({', '.join(a.arg for a in fn.args.args)}):"
            lines[fn.lineno - 1] = head + "\n" * lines[fn.lineno - 1].endswith("\n")
    return "".join(lines)


def bare(s):
    """Functions without annotations: only verified facts give their types."""
    programs, count = [], 0

    def ask(source, given, reason, *parts, types="rules", entry=None):
        nonlocal count
        info, result = s.strict_candidate(source.encode(), facts=given, types=types, entry=entry)
        assert (result is None) == (reason is not None) and info["reason"] == reason, (source, info)
        assert all(p in info["detail"] for p in parts), (parts, info["detail"])
        assert info["source"] == digest(source.encode())
        count += 1
        return info, result
    for written, calls, changes in ADMITTED:
        full, same = s.strict_candidate(written.encode())
        source = without_types(written, full["name"])
        if not full["obligations"]:  # Functions without parameters: the last statement gives the result.
            info, result = ask(source, None, None)
            assert result.lean_code == same.lean_code and [g["type"] for g in info["given"]] == ["int"]
            continue
        given = {**list_of_facts(full), "facts": [{**f, "source": digest(source.encode())} for f in list_of_facts(full)["facts"]]}
        ids = [o["id"] for o in full["obligations"]]
        for types in ("rules", "facts"):
            # No fact, and facts that are only proposed: every place is named, and nothing says its type.
            for less in (None, {**given, "facts": [{**f, "status": "unverified"} for f in given["facts"]]}):
                info, _ = ask(source, less, "argument-type-unjustified", *ids, types=types)
                assert sorted(o["id"] for o in info["obligations"]) == sorted(ids) and not info["given"]
                assert all(o["conclusion"] is None and o["by"] is None and not o["declared"] for o in info["obligations"])
            # All of them: the program and the theorem are those of the file with annotations.
            info, result = ask(source, given, None, types=types)
            assert result.lean_code == same.lean_code and info["certificate"] == full["certificate"]
            assert info["proved"] == full["proved"] and info["emitted"] == full["emitted"]
            assert [o["by"] for o in info["obligations"]] == ["fact"] * len(ids)
            assert sorted(i for g in info["given"] for i in g.get("obligations", [])) == sorted(ids)
            # One less: this one is named, and no other.
            for i, name in enumerate(o["obligation"] for o in given["facts"]):
                less = {**given, "facts": given["facts"][:i] + given["facts"][i + 1:]}
                info, _ = ask(source, less, "argument-type-unjustified", name, types=types)
                assert info["detail"].startswith(name) and ";" not in info["detail"]
        for old, new in changes:
            refused(s, info_ir(s, source, given), full["certificate"], same.lean_code.replace(old, new, 1), "emitted")
        programs.append((source, same.lean_code, [(full["name"], *c) for c in calls]))

    def facts_of(source, *said):
        return dict(schema=1, facts=[dict(obligation=o, conclusion=c, source=digest(source.encode()), status="verified",
                                          certificate="test") for o, c in said])
    note = "def note(xs, v):\n    xs.append(v)\n\n"
    source = note + "def f(a: list[int]) -> None:\n    note(a, len(a))\n    note(a, a[0])\n"
    places = ["f@5:4/0", "f@5:4/1", "f@6:4/0", "f@6:4/1"]
    kinds = ["live-int-list", "exact-int"] * 2
    good = facts_of(source, *zip(places, kinds))
    ask(source, good, None)
    # Two calls that do not agree.
    wrong = facts_of(source, *zip(places, [*kinds[:3], "live-int-list"]))
    ask(source, wrong, "argument-types-disagree", "f@5:4/1: exact-int", "f@6:4/1: live-int-list")
    # One place, two conclusions; a conclusion that is no type here; another source; another place; no certificate.
    twice = facts_of(source, *zip(places, kinds), (places[1], "live-int-list"))
    ask(source, twice, "fact-refused", "says exact-int and live-int-list")
    ask(source, facts_of(source, *zip(places, ["live-int-list", "exact-bool"] * 2)), "fact-refused", "no type of this rule")
    for change, part in [(dict(source=digest(b"other")), "another source"), (dict(obligation="f@5:4/2"), "no such obligation"),
                         (dict(certificate=None), "no certificate"), (dict(status="proved"), "status")]:
        bad = copy.deepcopy(good)
        bad["facts"][1].update(change)
        ask(source, bad, "fact-refused", part)
    # Facts that agree and are false: the file read with these types does not hold together.
    ask(source, facts_of(source, *zip(places, ["exact-int"] * 4)), "unsupported-effects-or-types")
    ask(source, facts_of(source, *zip(places, ["live-int-list"] * 4)), "unsupported-effects-or-types")
    text = source.replace("append(v)", "append(1)")
    info, _ = ask(text, facts_of(text, *zip(places, ["live-int-list"] * 4)), "argument-type-unjustified", "f@5:4/1")
    assert [g["type"] for g in info["given"]] == ["list[int]"] * 2
    # `True` is no integer, whatever the fact says: `blocks` knows its type, so the place is named.
    text = source.replace("a[0]", "True")
    ask(text, facts_of(text, *zip(places, kinds)), "argument-type-unjustified", places[3])
    for value in ("'a'", "None", "1.0"):
        text = source.replace("a[0]", value)
        ask(text, facts_of(text, *zip(places, kinds)), "unsupported-effects-or-types", "Constant")
    # One parameter with its annotation: its rule is the one of before, and a fact that denies it is refused.
    half = source.replace("(xs, v)", "(xs: list[int], v)")
    ask(half, None, "argument-type-unjustified", places[1], places[3])
    some = facts_of(half, (places[1], "exact-int"), (places[3], "exact-int"))
    info, _ = ask(half, some, None)
    assert [o["by"] for o in info["obligations"]] == ["rule", "fact"] * 2
    info, _ = ask(half, some, "argument-type-unjustified", places[0], places[2], types="facts")
    assert places[1] not in info["detail"]
    ask(half, facts_of(half, *zip(places, ["exact-int"] * 4)), "fact-refused", "is asked")
    # The entry: its types are hypotheses that its text must say.
    text = source.replace("(a: list[int])", "(a)")
    ask(text, facts_of(text, *zip(places, kinds)), "entry-type-missing", "`a` of `f`")
    text = source.replace(" -> None", "")
    ask(text, facts_of(text, *zip(places, kinds)), "entry-type-missing", "the result of `f`")
    # A function that no call reaches: nothing gives its types.
    text = source + "\ndef other(z):\n    note(z, 1)\n"
    ask(text, facts_of(text, *zip(places, kinds), ("other@9:4/0", "live-int-list"), ("other@9:4/1", "exact-int")),
        "argument-type-unjustified", "no call gives a type to `z` of `other`", entry="f")
    text = source.replace("note(a, a[0])", "note(a)")
    ask(text, None, "unsupported-effects-or-types", "number of arguments")
    return programs, count


def info_ir(s, source, given):
    return s.strict_candidate(source.encode(), facts=given)[0]["trace"]["frontend"]


def main():
    watch()
    wrong = count = forged = 0
    with Session(mode="run", best_effort=False) as s:
        programs = []
        for source, calls, changes in ADMITTED + LOOPS:
            info, result = s.strict_candidate(source.encode())
            assert result is not None, (source, info)
            cert, code, ir = info["certificate"], result.lean_code, info["trace"]["frontend"]
            assert info["rule"] == "calls" and info["mode"] == "heap" and info["name"] == cert["entry"]
            assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            assert all(o["by"] == "rule" for o in info["obligations"])
            assert info["proved"]["hypotheses"]["plain"]["computed"] == ((source, calls, changes) in ADMITTED), source
            other, again = s.strict_candidate(rename(source).encode())
            assert again is not None and other["proved"]["function"] == info["proved"]["function"], other
            for old, new in changes:
                assert old in code, (old, code)
                refused(s, ir, cert, code.replace(old, new, 1), "emitted")
                wrong += 1
            # The certificate: a fact, an obligation or a function less, another text, another order.
            for part in ("facts", "obligations"):
                for i in range(len(cert[part])):
                    refused(s, ir, {**cert, part: cert[part][:i] + cert[part][i + 1:]}, code, "certificate", part)
                    forged += 1
            for i, o in enumerate(cert["obligations"]):
                lie = [*o[:3], "exact-int" if o[3] != "exact-int" else "live-int-list", *o[4:]]
                refused(s, ir, {**cert, "obligations": [*cert["obligations"][:i], lie, *cert["obligations"][i + 1:]]}, code,
                        "certificate", "obligations")
                forged += 1
            fs = cert["functions"]
            refused(s, ir, {**cert, "functions": fs[:-1]}, code, "function", "order")
            if len(fs) > 1:
                refused(s, ir, {**cert, "functions": fs[::-1]}, code, "function")
            refused(s, ir, {**cert, "functions": [[n, b + "return 0; ", w] for n, b, w in fs]}, code, "certificate", "body")
            refused(s, ir, {**cert, "mode": "value"}, code, "certificate", "observable-state-requires-heap")
            refused(s, ir, {**cert, "entry": "nobody"}, code, "certificate", "entry")
            forged += 5
            programs.append((source, code, [(cert["entry"], *c) for c in calls] + [sample(info)][:(source, calls, changes) in ADMITTED]))  # A loop of `LOOPS` may not end.
        for source, reason, part in KEPT_OUT:
            info, result = s.strict_candidate(source.encode())
            if reason == "blocks":
                assert result is not None and info["rule"] == "blocks", (source, info)
                try:
                    propose(ast.parse(source))
                except Outside as why:
                    assert part in str(why), (source, why)
                else:
                    raise AssertionError(source)
                continue
            assert result is None and (info["reason"] == reason or not reason), (source, info)
            assert part in info.get("detail", "") + str(info.get("error")), (source, info)
        # Several functions called from outside, each with its certificate; one that is named; and the mode that was asked for.
        source = (NOTE + "def f(a: list[int]) -> None:\n    note(a)\n\ndef g(a: list[int]) -> None:\n    note(a)\n").encode()
        info, result = s.strict_candidate(source)
        assert result is not None and info["rule"] == "calls" and [e["name"] for e in info["entries"]] == ["f", "g"], info
        assert s.strict_candidate(source, entry="g")[0]["certificate"]["entry"] == "g"
        assert s.strict_candidate(source, "value", entry="g")[0]["reason"] == "observable-state-requires-heap"
        assert s.strict_candidate(source, entry="h")[1] is None
        # The backend refuses that name too.
        source = "def g(a: list[int]) -> int:\n    return 1\n\ndef f(a: list[int]) -> int:\n    return len(a)\n"
        info, result = s.strict_candidate(source.encode(), entry="f")
        cert = json.loads(json.dumps(info["certificate"]).replace('"g"', '"__builtins__"'))
        refused(s, s.to_json_ir(source.replace("def g(", "def __builtins__(")), cert, result.lean_code, "function", "name-capture: __builtins__")
        # The proposer is not trusted: recursion, in the IR, with a certificate that hides it.
        source = "def g(n: int) -> int:\n    return f(n)\n\ndef f(n: int) -> int:\n    return g(n)\n"
        refused(s, s.to_json_ir(source), dict(rule="calls", mode="heap", entry="f", functions=[["g", "return f1(v0, ); ", []],
                ["f", "return f0(v0, ); ", []]], facts=[], obligations=[]), "", "function", "no function read before")
        # A loop with a call, hidden by the certificate: the check of the types refuses it.
        ir = s.to_json_ir(source := KEPT_OUT[[k[2] for k in KEPT_OUT].index("loop-with-calls")][0])
        body = "for v2 in v0: [v1.append(v2); ]; f0(v1, ); "
        at = next(n for n in ast.walk(ast.parse(source)) if isinstance(n, ast.Call) and ast.unparse(n) == "note(b)")
        refused(s, ir, dict(rule="calls", mode="heap", entry="f", functions=[["note", "v0.append(len(v0)); ", ["v0"]], ["f", body, ["v1"]]],
                facts=[["live-int-list", 0], ["live-int-list", 1], ["builtin-len"], ["append-succeeds"], ["functions-kept"],
                       ["calls-succeed"]],
                obligations=[[f"f@{at.lineno}:{at.col_offset}/0", "note", "xs", "live-int-list", at.lineno, at.args[0].col_offset]]),
                "", "certificate", "ill-typed")
        # The callee is another one in the IR and in the Lean: only CPython's tree tells.
        source = ADMITTED[2][0].replace("size(a, 0)", "size(b, 0)")
        info, result = s.strict_candidate(source.encode())
        ir = copy.deepcopy(s.strict_candidate(ADMITTED[2][0].encode())[0]["trace"]["frontend"])
        refused(s, ir, info["certificate"], result.lean_code, "certificate", "body")
        asked = facts(s)
        untyped, answers = bare(s)
        programs += untyped
        rand = random.Random(34)
        maker, taken, tried = Maker(rand), 0, 0
        while taken < 60:
            source, calls = maker.file()
            info, result = s.strict_candidate(source.encode(), entry="entry")
            tried += 1
            if result is None:
                assert info["reason"] in ("failed-or-degraded", "certificate-refused"), (source, info)
                assert tried < 66, (source, info)
                continue
            taken += 1
            programs.append((source, result.lean_code, [("entry", *c) for c in calls]))
        count = sum(compared(programs[i:i + 12]) for i in range(0, len(programs), 12))
    print(f"calls between functions passed: {len(ADMITTED) + len(LOOPS)} files and their renamed variants, {taken} files at random of {tried}, "
          f"{count} calls as in Python, {wrong} wrong translations, {forged} forged certificates, {len(KEPT_OUT)} forms refused, "
          f"{asked} answers with facts, {len(untyped)} files without annotations and {answers} answers on such files")


if __name__ == "__main__":
    main()
