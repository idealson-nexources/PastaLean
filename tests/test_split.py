"""The split of one function between translated Lean and an interpreter (`src/split.py`).

1. The programs of `SPLIT` are split and proved; their altered programs and certificates are refused.
2. They run with an interpreter written in Lean (`HOST`), whose property counts its calls, looks at the lists, appends
   to those of the caller, binds names again, begins to trace or raises: the same end and the same lists as CPython.
3. The programs of `REFUSED` are refused.
"""
import copy
import itertools

from pastalean import Session
from pastalean.backend.lean import run_program
from pastalean.split import split

MODULE = '''
def weighted(xs: list[int]) -> int:
    i, acc = 0, 0
    while i < len(xs):
        acc += (i + 1) * xs[i]
        i += 1
    return acc


def above(xs: list[int], k: int) -> int:
    n = 0
    for x in xs:
        if x > k:
            n += 1
    return n


class Gate:
    def __init__(self, cell, fail, more):
        self.cell, self.fail, self.more, self.calls = cell, fail, more, 0
        self.seen = None

    @property
    def value(self):
        self.calls += 1
        self.seen = len(self.cell)
        self.cell.append(7)
        self.more()
        if self.fail:
            raise ValueError("after callback")
        return self.cell


'''
SPLIT = {
    "mixed": '''def mixed(xs, d, gate):
    total = weighted(xs)
    d["a"].append(total)
    y = gate.value
    return len(d["b"]), y is d["b"]
''',
    # a pure region after the property: the list and the name are looked at again
    "twice": '''def twice(xs, d, gate):
    first = weighted(xs)
    gate.value
    second = weighted(xs)
    if first < second:
        d["a"].append(second)
        first = second - first
    else:
        d["b"].append(-1)
    return first, d["a"] is d["b"]
''',
    # two pure functions, one with an integer, and a property on one path
    "arms": '''def arms(xs, d, gate):
    n = above(xs, 2)
    if d["a"] is not d["b"]:
        d["b"].append(n)
        y = gate.value
        return weighted(xs), y is d["a"]
    return n, d["a"] is xs
''',
}
REGIONS = {"mixed": "pure state interpreted state", "twice": "pure interpreted pure state",
           "arms": "pure state interpreted pure state"}
REGION = 'rt.region "weighted" ["len"] [.ints] (fun gs => weighted_array (PastaLean.Split.intsAt gs 0)) [v0]'
READ = '    let t3 ← rt.attr v2 "value"\n'
APPEND = '    rt.append t2 v3\n'
#: Wrong programs for `mixed`: each says what it does wrong.
ALTERED = {
    "property read twice": [(READ, READ + '    let _ ← rt.attr v2 "value"\n')],
    "copy returned": [("(rt.bool t7)", "(rt.bool false)")],
    "last write lost": [(APPEND, "")],
    "last write lost on an exception": [
        ("[Monad m]", "[Monad m] {X : Type} [MonadExceptOf X m]"),
        (APPEND, ""), (READ, "    let t3 ← tryCatchThe X (rt.attr v2 \"value\") throw\n" + APPEND)],
    "append after the property": [(APPEND, ""), (READ, READ + APPEND)],
    "other list written": [('rt.item v1 "a"', 'rt.item v1 "b"')],
    "i for i + 1": [("(i +ₚ (1 : Int)) *ₚ", "i *ₚ")],
    # what the regions look at
    "who traces not asked": [("  if ← rt.quiet then\n", "  if true then\n")],
    "len not looked at": [('["len"]', "[]")],
    "arguments not looked at": [(REGION, "pure (rt.int (weighted_array #[]))")],
    "call made by the interpreter": [(REGION, 'rt.call "weighted" [v0]')],
    "other function named": [('rt.region "weighted"', 'rt.region "above"')],
    "read before the write": [(APPEND, ""), ("    let t4 ←", APPEND + "    let t4 ←")],
    "length kept": [("let t4 ← rt.item v1 \"b\"\n    let t5 ← rt.len t4", "let t4 ← rt.item v1 \"b\"\n    let t5 := rt.int 1")],
    "integer for a list": [("rt.pair t5", "rt.pair v3")],
}
#: Certificates for `mixed` that say something else than the function.
FORGED = {
    "regions": lambda c: c["regions"][2].__setitem__(0, "state"),
    "checks": lambda c: c["checks"].pop(),
    "cost": lambda c: c["cost"].update(handed=0),
    "assumes": lambda c: c["assumes"].pop(),
    "callees": lambda c: c["callees"][0]["uses"].pop(),
    "body": lambda c: c.update(body=c["body"].replace('v1["a"]', 'v1["b"]')),
}
CALL = "def f(xs, d, gate):\n    n = {}(xs)\n    return gate.value\n"
#: The module before the function, the function, and a part of the reason.
REFUSED = [
    # the called function is no pure region
    ("def g(xs: list[int]) -> int:\n    xs.append(1)\n    return len(xs)\n", CALL.format("g"), "it writes"),
    ("def g(xs: list[int]) -> int:\n    ys = [1]\n    return len(ys)\n", CALL.format("g"), "it makes a list"),
    ("def g(xs):\n    return len(xs)\n", CALL.format("g"), "g is not a pure region"),
    ("def g(xs: list[int]) -> int:\n    return xs[0]\n", CALL.format("g"), "an index is not proved"),
    ("def g(xs: list[int]) -> int:\n    print(1)\n    return 1\n", CALL.format("g"), "g is not a pure region"),
    ("def g(n: int) -> int:\n    while n > 0:\n        n += 1\n    return n\n", CALL.format("g"), "not proved to be the one"),
    # it may be another one
    ("weighted = 1\n", CALL.format("weighted"), "bound by the module"),
    ("from os import *\n", CALL.format("weighted"), "bound by the module"),
    ("def weighted(xs: list[int]) -> int:\n    return 1\n", CALL.format("weighted"), "not one function"),
    ("@print\ndef g(xs: list[int]) -> int:\n    return 1\n", CALL.format("g"), "signature"),
    ("", "def f(xs, weighted):\n    return weighted(xs)\n", "expected"),
    ("", "def f(xs):\n    n = weighted(xs)\n    weighted = 1\n    return n\n", "name-capture"),
    # Python code may run where its effects would come at another moment than here
    ("", 'def f(xs, d, gate):\n    n = weighted(xs)\n    d["a"].append(gate.value)\n    return n\n', "expected"),
    ("", "def f(xs, d, gate):\n    return weighted(gate.value)\n", "expected"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    gate.go(n)\n    return n\n", "method go"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    if gate.value:\n        n = 0\n    return n\n", "condition"),
    # outside of the operations
    ("", 'def f(xs, d, gate):\n    n = weighted(xs)\n    d["a"] = xs\n    return gate.value\n', "Assign"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    xs += [n]\n    return gate.value\n", "AugAssign"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    try:\n        gate.value\n    except ValueError:\n        n = 0\n"
         "    return n\n", "Try"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    for x in xs:\n        gate.value\n    return n\n", "For"),
    ("", "def f(xs, d, gate):\n    yield weighted(xs)\n", "Yield"),
    ("", "async def f(xs, d, gate):\n    return weighted(xs)\n", "not one function"),
    ("", "def f(xs, d, gate):\n    if xs is d:\n        n = weighted(xs)\n    return n\n", "unbound-name"),
    ("", "def f(xs, d, gate):\n    return gate.value\n", "no pure region"),
]
#: What the property does besides, in Python and for `HOST`.
MORE = dict(nothing="pass", append="d['a'].append(8)", extend="xs.append(5)", text="xs.append('x')",
            edge="d['b'] = [9]", rebind="env['weighted'] = lambda xs: -len(xs)", trace="env['traced'] = True")
LISTS = [[2, 3, 5], [], [10**30, -7, 0], [True, 2]]
HOST = '''
namespace Demo
open PastaLean.Strict.Splits PastaLean.Split

/-- What the interpreter holds besides the lists: the instance, a name that was bound again, a tracer. -/
structure Held where
  cell : Value
  fail : Bool
  more : String
  calls : Int := 0
  seen : Int := 0
  bound : Bool := false
  traced : Bool := false

abbrev Run := M String Held

def content (v : Value) : Run (List Value) := do
  match cell? (← get) v with | some (.list xs) => return xs | _ => return []

def write (r : Nat) (c : Cell) : Run Unit := modify fun w =>
  { w with heap := ⟨w.heap.store.update r c, max w.heap.next (r + 1), PastaLean.wf_write w.heap r c⟩ }

def push (v x : Value) : Run Unit := do
  if let .list r := v then write r (.list ((← content v) ++ [x]))

/-- The lists are at 0 (`xs`), 1 and 2 (or 1 twice), the dict at 3. -/
def host : Host String Held where
  raised e := e.kind
  quiet w := !w.rest.traced
  still n w := n != "weighted" || !w.rest.bound
  whole _ := throw "whole"
  call f args := do
    let xs ← content (args.headD .none)
    if (← get).rest.bound && f == "weighted" then return .int (-xs.length)
    let mut acc := 0
    let mut i := 0
    for x in xs do
      i := i + 1
      match x with
      | .int n => acc := acc + i * n | .bool b => acc := acc + (if b then i else 0) | _ => throw "TypeError"
    if let some (Value.int k) := args[1]? then
      return .int (xs.filter fun | .int n => n > k | .bool b => (if b then 1 else 0) > k | _ => false).length
    return .int acc
  attr _ _ := do
    let g := (← get).rest
    modify fun w => { w with rest := { g with calls := g.calls + 1, seen := 0 } }
    let n := (← content g.cell).length
    modify fun w => { w with rest := { w.rest with seen := n } }
    push g.cell (.int 7)
    match g.more with
    | "append" => push (.list 1) (.int 8)
    | "extend" => push (.list 0) (.int 5)
    | "text" => push (.list 0) (.other 1)
    | "edge" =>
      write 4 (.list [.int 9])
      write 3 (.dict [("a", .list 1), ("b", .list 4)])
    | "rebind" => modify fun w => { w with rest := { w.rest with bound := true } }
    | "trace" => modify fun w => { w with rest := { w.rest with traced := true } }
    | _ => pure ()
    if g.fail then throw "ValueError"
    return g.cell
  item _ _ := throw "item"
  len _ := throw "len"
  append _ _ := throw "append"
  same _ _ _ := false
  bin _ _ _ := throw "bin"
  rel _ _ _ := throw "rel"

partial def text : Value → String
  | .int n => toString n | .bool b => if b then "True" else "False" | .none => "None"
  | .pair a b => s!"({text a}, {text b})" | .other _ => "'x'" | .list r => s!"list {r}" | .dict r => s!"dict {r}"

def show' (w : World Held) (v : Value) : String :=
  match cell? w v with | some (.list xs) => "[" ++ ", ".intercalate (xs.map text) ++ "]" | _ => "?"

def begin' (xs : List Value) (shared fail : Bool) (more : String) : World Held :=
  let b := if shared then 1 else 2
  let cells : List Cell := [.list xs, .list [.int 1], .list [.int 1], .dict [("a", .list 1), ("b", .list b)]]
  let h : PastaLean.Heap Cell := cells.foldl (init := ⟨fun _ => none, 0, fun _ _ => rfl⟩) fun h c =>
    ⟨h.store.update h.next c, h.next + 1, PastaLean.wf_alloc h c⟩
  ⟨h, { cell := .list b, fail, more, traced := more == "traced" }⟩

def out (f : Runtime Run Value → Value → Value → Value → Run Value) (xs : List Value) (shared fail : Bool)
    (more : String) : IO Unit := do
  let (said, w) := match (f host.runtime (.list 0) (.dict 3) (.other 0)).run (begin' xs shared fail more) with
    | .ok v w => (text v, w) | .error e w => (e, w)
  let b := match cell? w (.dict 3) with | some (.dict d) => (d.lookup "b").getD .none | _ => .none
  IO.println s!"{said} | {show' w (.list 0)} {show' w (.list 1)} {show' w b} | {w.rest.calls} {w.rest.seen}"
end Demo

def main : IO Unit := do
'''


def cpython(name, xs, shared, fail, more):
    """The same line as `Demo.out`, by the Python that runs this."""
    if more == "traced":
        a = [1]
        return f"whole | {xs} {a} {a} | 0 0"
    env = {}
    exec(MODULE + SPLIT[name], env)
    xs, a = list(xs), [1]
    d = {"a": a, "b": a if shared else [1]}
    gate = env["Gate"](d["b"], fail, lambda: exec(MORE[more], dict(d=d, xs=xs, env=env)))
    try:
        said = env[name](xs, d, gate)
    except Exception as error:
        said = type(error).__name__
    return f"{said} | {xs} {a} {d['b']} | {gate.calls} {gate.seen or 0}"


def value(x):
    return f".bool {str(x).lower()}" if isinstance(x, bool) else f".int ({x})"


def runs(name, code):
    expected, lines = [], []
    for xs, shared, fail, more in itertools.product(LISTS, (True, False), (False, True), [*MORE, "traced"]):
        expected.append(cpython(name, xs, shared, fail, more))
        lines.append(f"  Demo.out PastaLean.User.Root.{name} [{', '.join(map(value, xs))}] {str(shared).lower()} "
                     f"{str(fail).lower()} \"{more}\"\n")
    run = run_program(code + HOST + "".join(lines), timeout=180)
    assert run.ok, (name, run)
    got = run.stdout.splitlines()
    assert len(got) == len(expected), (name, len(got))
    for line, want, have in zip(lines, expected, got):
        assert want == have, f"{name}{line}CPython: {want}\nsplit:   {have}"
    return len(got)


def main():
    count = 0
    with Session(mode="run", best_effort=False) as s:
        for name, source in SPLIT.items():
            info, code = split(s, (MODULE + source).encode(), name)
            assert code, info
            assert " ".join(k for k, _ in info["certificate"]["regions"]) == REGIONS[name], info["certificate"]["regions"]
            assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            assert "compiled Lean" in info["remark"]
            count += runs(name, code)
            if name != "mixed":
                continue
            ir = s.to_json_ir(MODULE + source)
            for what, changes in ALTERED.items():
                wrong = code
                for old, new in changes:
                    assert old in wrong, (what, old)
                    wrong = wrong.replace(old, new) if what == "i for i + 1" else wrong.replace(old, new, 1)
                verdict = s.certify(ir, info["certificate"], wrong)
                assert verdict["result"] and not verdict["accepted"] and verdict["stage"] == "emitted", (what, verdict)
            for what, change in FORGED.items():
                forged = copy.deepcopy(info["certificate"])
                change(forged)
                verdict = s.certify(ir, forged, code)
                assert verdict["result"] and not verdict["accepted"] and verdict["stage"] == "certificate", (what, verdict)
                assert verdict["why"] == what, (what, verdict)
        for before, source, part in REFUSED:
            info, code = split(s, (MODULE + before + source).encode(), "f")
            assert code is None and part in str(info.get("detail")) + str(info.get("error")), (source, info)
    print(f"{len(SPLIT)} programs split and proved, {count} runs as CPython; {len(ALTERED)} altered programs, "
          f"{len(FORGED)} forged certificates and {len(REFUSED)} programs refused")


if __name__ == "__main__":
    main()
