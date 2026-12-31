"""The split of one function between translated Lean and an interpreter (`src/split.py`).

1. The programs of `SPLIT` are split and proved; their altered programs and certificates are refused.
2. They run with an interpreter written in Lean (`HOST`), whose property counts its calls, looks at the lists, appends
   to those of the caller, binds names again, begins to trace or raises, and whose dict may bind a name again when an
   item is read: the same end and the same lists as CPython.
3. Programs made at random run on objects that note each operation, the reads of global names included: the split does
   the same operations in the same order as CPython.
4. The programs of `REFUSED` are refused.
"""
import ast
import copy
import itertools
import random
import re
import types
from pathlib import Path

from pastalean import Session
from pastalean.backend.lean import run_program
from pastalean.split import outline, split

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


def logged(xs: list[int], n: int) -> int:
    if n > 3:
        xs.append(n)
    xs.append(len(xs))
    return len(xs) * n


class Watched(dict):
    """A dict that runs `then` when an item is read."""
    def __getitem__(self, key):
        self.then()
        return dict.__getitem__(self, key)


class End:
    """An object that runs `then` at its end."""
    def __init__(self, then):
        self.then = then

    def __del__(self):
        self.then()


class Gate:
    def __init__(self, cell, fail, more):
        self.cell, self.fail, self.more, self.calls = cell, fail, more, 0
        self.seen = None

    @property
    def value(self):
        self.calls += 1
        self.seen = len(self.cell)
        self.cell.append(7)
        last = self.more()
        if self.fail:
            raise ValueError("after callback")
        return last or self.cell


'''
ROOT = Path(__file__).resolve().parent.parent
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
    # `weighted` and `len` are looked up before the argument, which may bind them again
    "early": '''def early(xs, d, gate):
    first = weighted(gate.value)
    n = len(d["b"])
    return first + n, weighted(xs)
''',
    # `y` and `z` hold what the property gave, also when nothing reads them any more
    "held": '''def held(xs, d, gate):
    y = gate.value
    a = len(d["b"])
    b = weighted(xs)
    y = weighted(d["b"])
    c = len(d["b"])
    z = gate.value
    return b + (y * 1000), (a * 100) + (c * 10) + len(d["b"])
''',
    # a region that writes, on lists that may be one, and again after the property
    "ledger": '''def ledger(xs, d, gate):
    first = logged(d["a"], weighted(xs))
    y = gate.value
    n = logged(xs, len(d["b"]))
    return first + n, logged(d["b"], weighted(xs))
''',
    # expressions on integers: the property and a region stand between their parts
    "sums": '''def sums(xs, d, gate):
    n = len(xs) * 100 + len(gate.value) * -10 - len(xs)
    d["a"].append(n)
    return 3 - weighted(xs) * (n + len(d["b"])), n * n - 1
''',
}
REGIONS = {"mixed": "state pure state interpreted state", "twice": "state pure interpreted state pure state",
           "arms": "state pure state interpreted state pure state",
           "early": "state interpreted pure state pure",
           "ledger": "state pure writes interpreted state writes state pure writes",
           "held": "interpreted state pure state pure state interpreted pure state pure",
           "sums": "state interpreted state pure state pure state pure"}
REGION = 'rt.region t1 "weighted" ["len"] [.ints] (fun gs => weighted_array (PastaLean.Split.intsAt gs 0)) [v0]'
READ = '    let t4 ← rt.attr v2 "value"\n'
APPEND = '    rt.append t3 v3\n'
LEN = '    let t5 ← rt.load "len"\n'
ITEM = '    let t6 ← rt.item v1 "b"\n'
#: Wrong programs for `mixed`: each says what it does wrong.
ALTERED = {
    "property read twice": [(READ, READ + '    let _ ← rt.attr v2 "value"\n')],
    "copy returned": [("(rt.bool t9)", "(rt.bool false)")],
    "last write lost": [(APPEND, "")],
    "last write lost on an exception": [
        ("[Monad m]", "[Monad m] {X : Type} [MonadExceptOf X m]"),
        (APPEND, ""), (READ, "    let t4 ← tryCatchThe X (rt.attr v2 \"value\") throw\n" + APPEND)],
    "append after the property": [(APPEND, ""), (READ, READ + APPEND)],
    "other list written": [('rt.item v1 "a"', 'rt.item v1 "b"')],
    "i for i + 1": [("(i +ₚ (1 : Int)) *ₚ", "i *ₚ")],
    # what the regions look at
    "who traces not asked": [("  if ← rt.quiet then", "  if true then")],
    "len not looked at": [('["len"]', "[]")],
    "arguments not looked at": [(REGION, "pure (rt.int (weighted_array #[]))")],
    "call made by the interpreter": [(REGION, 'rt.call t1 [v0]')],
    "other function named": [('rt.region t1 "weighted"', 'rt.region t1 "above"')],
    "read before the write": [(APPEND, ""), (LEN, APPEND + LEN)],
    "length kept": [("let t7 ← rt.call t5 [t6]", "let t7 := rt.int 1")],
    "integer for a list": [("rt.pair t7", "rt.pair v3")],
    # the moment when a name is looked up
    "len looked up after its argument": [(LEN, ""), (ITEM, ITEM + LEN)],
    "len looked up twice": [("rt.call t5 [t6]", "rt.call (← rt.load \"len\") [t6]")],
    "function not the one that was looked up": [("rt.region t1", "rt.region (← rt.load \"weighted\")")],
    "function looked up after the write": [(APPEND, "    let _ ← rt.load \"weighted\"\n" + APPEND)],
    # who holds the locals
    "local not held": [("    rt.put fr 4 v4\n", "")],
    "local held in the place of another": [("rt.put fr 4 v4", "rt.put fr 3 v4")],
    "local held too late": [("    rt.put fr 4 v4\n", ""), (LEN, LEN + "    rt.put fr 4 v4\n")],
    "argument not held": [("rt.frame [v0, v1, v2]", "rt.frame [v0, v1]")],
    "no frame": [("rt.frame [v0, v1, v2] fun fr => do\n", "do\n    let fr := rt.unit\n")],
}
EARLY = '    let t1 ← rt.load "weighted"\n', '    let t2 ← rt.attr v2 "value"\n'
#: The same for `early`.
ALTERED_EARLY = {"weighted looked up after its argument": [(EARLY[0], ""), (EARLY[1], EARLY[1] + EARLY[0])]}
#: Certificates for `mixed` that say something else than the function.
FORGED = {
    "regions": lambda c: c["regions"][3].__setitem__(0, "state"),
    "checks": lambda c: c["checks"].pop(),
    "cost": lambda c: c["cost"].update(handed=0),
    "assumes": lambda c: c["assumes"].pop(),
    "callees": lambda c: c["callees"][0]["uses"].pop(),
    "body": lambda c: c.update(body=c["body"].replace('v1["a"]', 'v1["b"]')),
}
OWN = ("PastaLean.Split.appended (fun r => logged r (PastaLean.Split.intAt gs 1)) (PastaLean.Split.intsAt gs 0)")
#: The same for `ledger`.
ALTERED_LEDGER = {
    "nothing written": [(OWN, f"(({OWN}).1, [])")],
    "written twice": [(OWN, f"(({OWN}).1, ({OWN}).2 ++ ({OWN}).2)")],
    "written in the other order": [(OWN, f"(({OWN}).1, ({OWN}).2.reverse)")],
    "wrong integer written": [("PastaLean.pyAppend __hc_l n)", "PastaLean.pyAppend __hc_l (n +ₚ (1 : Int)))")],
    "length read before the write": [
        ("PastaLean.pyLen (← PastaLean.readRefM xs) *ₚ n", "(PastaLean.pyLen (← PastaLean.readRefM xs) -ₚ (1 : Int)) *ₚ n")],
    "call made by the interpreter": [("rt.writes t1", "(fun f _ _ _ _ vs => rt.call f vs) t1")],
    "len not looked at": [('"logged" ["len"]', '"logged" []')],
}
#: Certificates for `ledger`.
FORGED_LEDGER = {
    "regions": lambda c: next(x for x in c["regions"] if x[0] == "writes").__setitem__(0, "pure"),
    "callees": lambda c: c["callees"][0]["facts"].pop(),
}
SIZE = '''
      do
        -- state
        let t1 ← rt.load "len"
        let t2 ← rt.call t1 [v0]
        pure t2,'''
VALUE = '''
      do
        let t3 ← rt.load "len"
        -- interpreted
        let t4 ← rt.attr v2 "value"
        -- state
        let t5 ← rt.call t3 [t4]
        pure t5,'''
#: The same for `sums`.
ALTERED_SUMS = {
    "another number": [("n 0 * 100", "n 0 * 101")],
    "another operation": [("n 2)", "n 1)")],
    "another expression for the interpreter": [("(.leaf 0) (.lit 100)", "(.leaf 0) (.lit 101)")],
    "the parts in another order": [("(.leaf 0)", "(.leaf 9)"), ("(.leaf 1)", "(.leaf 0)"), ("(.leaf 9)", "(.leaf 1)")],
    "the property read before the first part, and each number at its place": [
        (SIZE + VALUE, VALUE + SIZE), ("(.leaf 0)", "(.leaf 9)"), ("(.leaf 1)", "(.leaf 0)"), ("(.leaf 9)", "(.leaf 1)"),
        ("n 0", "n 9"), ("n 1", "n 0"), ("n 9", "n 1")],
    "a region with the name of another": [('"expression 1"', '"expression 2"')],
    "a part that is there before it is evaluated": [("[] [\n", "[7] [\n")],
    "a part evaluated before the expression": [("[\n      do\n", "[\n      do\n        let _ ← rt.attr v2 \"value\"\n")],
}
FORGED_SUMS = {
    "regions": lambda c: next(x for x in c["regions"] if x[0] == "pure").__setitem__(0, "state"),
    "checks": lambda c: c["checks"].pop(1),
    "expressions": lambda c: c["expressions"].pop(),
}
CALL = "def f(xs, d, gate):\n    n = {}(xs)\n    return gate.value\n"
#: The module before the function, the function, and a part of the reason.
REFUSED = [
    # the called function is no pure region
    ("def g(xs: list[int]) -> int:\n    for i in range(2):\n        xs.append(i)\n    return 1\n", CALL.format("g"),
     "loop-in-heap-mode"),
    *((f"def g(xs: list[int]{more}) -> {to}:\n{body}", CALL.format("g"), "g writes, and is not") for more, to, body in [
        ("", "int", "    xs.append(1)\n    return xs[0]\n"), ("", "None", "    xs.append(1)\n"),
        (", ys: list[int]", "int", "    xs.append(1)\n    return len(ys)\n")]),
    ("def g(xs: list[int]) -> int:\n    return xs.pop()\n", CALL.format("g"), "g is not a pure region"),
    ("def g(xs: list[int]) -> int:\n    ys = [1]\n    return len(ys)\n", CALL.format("g"), "it makes a list"),
    ("def g(xs):\n    return len(xs)\n", CALL.format("g"), "g is not a pure region"),
    # `quiet` asks for room for one frame: a region replaces one call, never two.
    ("def h(xs: list[int]) -> int:\n    return len(xs)\n\ndef g(xs: list[int]) -> int:\n    return h(xs) + 1\n", CALL.format("g"), "g is not a pure region"),
    ("def g(xs: list[int]) -> int:\n    return xs[0]\n", CALL.format("g"), "an index is not proved"),
    ("def g(xs: list[int]) -> int:\n    print(1)\n    return 1\n", CALL.format("g"), "g is not a pure region"),
    ("def g(n: int) -> int:\n    while n > 0:\n        n += 1\n    return n\n", CALL.format("g"), "not proved to be the one"),
    # it may be another one
    ("weighted = 1\n", CALL.format("weighted"), "no pure region"),  # the interpreter calls what the name gives
    ("from os import *\n", CALL.format("weighted"), "bound by the module"),
    ("def weighted(xs: list[int]) -> int:\n    return 1\n", CALL.format("weighted"), "not one function"),
    ("@print\ndef g(xs: list[int]) -> int:\n    return 1\n", CALL.format("g"), "signature"),
    ("", "def f(xs, weighted):\n    return weighted(xs)\n", "expected"),
    ("", "def f(xs):\n    n = weighted(xs)\n    weighted = 1\n    return n\n", "name-capture"),
    # Python code may run where its effects would come at another moment than here
    ("", 'def f(xs, d, gate):\n    n = weighted(xs)\n    d["a"].append(gate.value)\n    return n\n', "expected"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    gate.go(k=n)\n    return n\n", "Call"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    if gate.value:\n        n = 0\n    return n\n", "condition"),
    # outside of the operations
    ("", 'def f(xs, d, gate):\n    n = weighted(xs)\n    d["a"] = xs\n    return gate.value\n', "Assign"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    xs += [n]\n    return gate.value\n", "AugAssign"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    try:\n        gate.value\n    except ValueError:\n        n = 0\n"
         "    return n\n", "Try"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    for x in xs:\n        gate.value\n    return n\n", "For"),
    ("", "def f(xs, d, gate):\n    n = weighted(xs)\n    return xs[1:]\n", "Subscript"),
    ("", "def f(xs, d, gate):\n    yield weighted(xs)\n", "Yield"),
    ("", "async def f(xs, d, gate):\n    return weighted(xs)\n", "not one function"),
    ("", "def f(xs, d, gate):\n    if xs is d:\n        n = weighted(xs)\n    return n\n", "unbound-name"),
    ("", "def f(xs, d, gate):\n    return gate.value\n", "no pure region"),
    # one operation is no region; nor are numbers alone, nor another operator
    ("", "def f(xs, d, gate):\n    return gate.value + 1\n", "no pure region"),
    ("", "def f(xs, d, gate):\n    gate.value\n    return 1 + 2 + 3\n", "no pure region"),
    ("", "def f(xs, d, gate):\n    return gate.value // 2 + 1 + len(xs)\n", "BinOp"),
    # the name of a call that the interpreter makes is no local, and not the function itself
    ("", "def f(xs, d, gate):\n    n = other(xs) * 2 + 1\n    other = 1\n    return n\n", "name-capture"),
    ("", "def f(xs, d, gate):\n    return f(xs, d, gate) * 2 + 1\n", "recursion"),
]
#: What the property does besides, in Python and for `HOST`.
MORE = dict(nothing="pass", append="d.get('a').append(8)", extend="xs.append(5)", text="xs.append('x')",
            edge="d['b'] = [9]", rebind="env['weighted'] = lambda xs: -len(xs)", trace="env['traced'] = True",
            length="env['len'] = lambda xs: -1",
            end="last = env['End'](lambda: d.get('b').append(6))",
            endtext="xs.append('x'); last = env['End'](lambda: d.get('b').append(6))")
#: What the dict does when an item is read: nothing, or one of the above.
WATCH = ["", "rebind", "length"]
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
  watch : String := ""
  /-- What `weighted` and `len` give. -/
  weighted : Nat := 101
  length : Nat := 100
  traced : Bool := false
  /-- The locals: those of the frame, or of the frame that the exception holds. -/
  locals : Array Value := #[]

abbrev Run := M String Held

def content (v : Value) : Run (List Value) := do
  match cell? (← get) v with | some (.list xs) => return xs | _ => return []

def write (r : Nat) (c : Cell) : Run Unit := modify fun w =>
  { w with heap := ⟨w.heap.store.update r c, max w.heap.next (r + 1), PastaLean.wf_write w.heap r c⟩ }

def push (v x : Value) : Run Unit := do
  if let .list r := v then write r (.list ((← content v) ++ [x]))

def bind (what : String) : Run Unit := modify fun w =>
  if what == "rebind" then { w with rest := { w.rest with weighted := 103 } }
  else if what == "length" then { w with rest := { w.rest with length := 104 } } else w

/-- Is it an object that adds 6 to `d["b"]` at its end? Each has its own number. -/
def ends : Value → Bool | .other n => n ≥ 1000 | _ => false

def finish (v : Value) : Run Unit := do
  if ends v && !(← get).rest.locals.contains v then
    if let some (.dict d) := cell? (← get) (.dict 3) then push ((d.lookup "b").getD .none) (.int 6)

/-- The end of the frame: the locals go in their order. -/
def leave : Run Unit := do
  for i in [0:(← get).rest.locals.size] do
    let v := (← get).rest.locals[i]?.getD .none
    modify fun w => { w with rest := { w.rest with locals := w.rest.locals.set! i .none } }
    finish v

/-- The lists are at 0 (`xs`), 1 and 2 (or 1 twice), the dict at 3: `d` is this cell, or the object 9, an instance of
`Watched`. The objects 100, 101, 102 and 105 are `len`, `weighted`, `above` and
`logged`, 103 and 104 what replaces the first two. -/
def host : Host String Held where
  raised e := e.kind
  quiet w := !w.rest.traced
  load n := do
    let g := (← get).rest
    match n with
    | "len" => return .other g.length | "weighted" => return .other g.weighted
    | "logged" => return .other 105 | _ => return .other 102
  kept n f _ := f == .other (match n with | "len" => 100 | "weighted" => 101 | "logged" => 105 | _ => 102)
  still n w := n != "len" || w.rest.length == 100
  frame args body := do
    modify fun w => { w with rest := { w.rest with locals := args.toArray } }
    let r ← body (.other 200)  -- an exception goes out from here, and keeps the locals
    leave
    return r
  put fr i v := do
    unless fr == .other 200 do throw "frame"
    let all := (← get).rest.locals
    let all := all ++ Array.replicate (i + 1 - all.size) .none
    modify fun w => { w with rest := { w.rest with locals := all.set! i v } }
    finish (all[i]!)
  whole _ := throw "whole"
  call f args := do
    if args.any ends && f == .other 101 then
      -- the frame of `weighted`, that the exception holds, has the object
      modify fun w => { w with rest := { w.rest with locals := args.toArray } }
      throw "TypeError"
    let xs ← content (args.headD .none)
    let short := (← get).rest.length == 104
    if f == .other 105 then
      let l := args.headD .none
      let some (Value.int n) := args[1]? | throw "TypeError"
      if n > 3 then push l (.int n)
      let size (ys : List Value) : Int := if short then -1 else ys.length
      push l (.int (size (← content l)))
      return .int (size (← content l) * n)
    if f == .other 104 then return .int (-1)
    if f == .other 103 then return .int (-xs.length)
    if f == .other 101 && short then return .int 0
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
    modify fun w => { w with rest := { w.rest with seen := if w.rest.length == 104 then -1 else n } }
    push g.cell (.int 7)
    match g.more with
    | "append" => push (.list 1) (.int 8)
    | "extend" => push (.list 0) (.int 5)
    | "text" => push (.list 0) (.other 1)
    | "edge" =>
      write 4 (.list [.int 9])
      write 3 (.dict [("a", .list 1), ("b", .list 4)])
    | "trace" => modify fun w => { w with rest := { w.rest with traced := true } }
    | "endtext" => push (.list 0) (.other 1)
    | what => bind what
    let given := if g.more == "end" || g.more == "endtext" then Value.other (1000 + g.calls.toNat) else g.cell
    if g.fail then
      -- the frame of the property, that the exception holds, has the object
      modify fun w => { w with rest := { w.rest with locals := w.rest.locals.push given } }
      throw "ValueError"
    return given
  item _ k := do
    bind (← get).rest.watch
    match cell? (← get) (.dict 3) with | some (.dict d) => return (d.lookup k).getD .none | _ => throw "KeyError"
  pick _ _ := throw "pick"
  append _ _ := throw "append"
  same _ _ _ := false
  bin _ _ _ := throw "bin"
  rel _ _ _ := throw "rel"

partial def text : Value → String
  | .int n => toString n | .bool b => if b then "True" else "False" | .none => "None"
  | .pair a b => s!"({text a}, {text b})" | .other _ => "'x'" | .list r => s!"list {r}" | .dict r => s!"dict {r}"

def show' (w : World Held) (v : Value) : String :=
  match cell? w v with | some (.list xs) => "[" ++ ", ".intercalate (xs.map text) ++ "]" | _ => "?"

def begin' (xs : List Value) (shared fail : Bool) (more watch : String) : World Held :=
  let b := if shared then 1 else 2
  let cells : List Cell := [.list xs, .list [.int 1], .list [.int 1], .dict [("a", .list 1), ("b", .list b)]]
  let h : PastaLean.Heap Cell := cells.foldl (init := ⟨fun _ => none, 0, fun _ _ => rfl⟩) fun h c =>
    ⟨h.store.update h.next c, h.next + 1, PastaLean.wf_alloc h c⟩
  ⟨h, { cell := .list b, fail, more, watch, traced := more == "traced" }⟩

def out (f : Runtime Run Value → Value → Value → Value → Run Value) (xs : List Value) (shared fail : Bool)
    (more watch : String) : IO Unit := do
  let d := if watch == "" then Value.dict 3 else .other 9
  let (said, w) := match (f host.runtime (.list 0) d (.other 0)).run (begin' xs shared fail more watch) with
    | .ok v w => (text v, w) | .error e w => (e, w)
  let b (w : World Held) := show' w (match cell? w (.dict 3) with | some (.dict d) => (d.lookup "b").getD .none | _ => .none)
  -- after the call, then after the exception
  let after := match leave.run w with | .ok _ w | .error _ w => w
  IO.println s!"{said} {b w} | {show' w (.list 0)} {show' after (.list 1)} {b after} | {w.rest.calls} {w.rest.seen}"
end Demo

'''


def cpython(name, xs, shared, fail, more, watch):
    """The same line as `Demo.out`, by the Python that runs this."""
    if more == "traced":
        a = [1]
        return f"whole {a} | {xs} {a} {a} | 0 0"
    env = {}
    exec(MODULE + SPLIT[name], env)
    xs, a = list(xs), [1]
    d = dict(a=a, b=a if shared else [1])
    if watch:
        d = env["Watched"](d)
        d.then = lambda: exec(MORE[watch], dict(env=env))

    def then():
        names = dict(d=d, xs=xs, env=env)
        exec(MORE[more], names)
        return names.pop("last", None)
    gate = env["Gate"](d.get("b"), fail, then)
    try:
        said = env[name](xs, d, gate)
        said = f"{said} {d.get('b')}"
    except Exception as error:
        said = f"{type(error).__name__} {d.get('b')}"  # the traceback holds the frame
    return f"{said} | {xs} {a} {d.get('b')} | {gate.calls} {gate.seen or 0}"


def value(x):
    return f".bool {str(x).lower()}" if isinstance(x, bool) else f".int ({x})"


def runs(name, code):
    expected, lines = [], []
    for xs, shared, fail, more, watch in itertools.product(LISTS, (True, False), (False, True), [*MORE, "traced"],
                                                           WATCH):
        if name in ("twice", "sums") and more.startswith("end"):
            continue  # no local receives this object: `HOST` is not told of its end
        expected.append(cpython(name, xs, shared, fail, more, watch))
        lines.append(f"  Demo.out PastaLean.User.Root.{name} [{', '.join(map(value, xs))}] {str(shared).lower()} "
                     f"{str(fail).lower()} \"{more}\" \"{watch}\"\n")
    parts = [lines[i:i + 100] for i in range(0, len(lines), 100)]  # a long `do` is too deep for Lean
    program = "".join(f"def part{i} : IO Unit := do\n{''.join(part)}\n" for i, part in enumerate(parts))
    program += "def main : IO Unit := do\n" + "".join(f"  part{i}\n" for i in range(len(parts)))
    run = run_program(code + HOST + program, timeout=400)
    assert run.ok, (name, run)
    got = run.stdout.splitlines()
    assert len(got) == len(expected), (name, len(got))
    for line, want, have in zip(lines, expected, got):
        assert want == have, f"{name}{line}CPython: {want}\nsplit:   {have}"
    return len(got)


#: An interpreter whose objects are names, and that notes what is asked.
NOTES = '''
namespace Notes
open PastaLean.Strict.Splits PastaLean.Split

structure Held where
  names : Array String
  events : Array String := #[]
abbrev Run := M String Held

def note (e : String) : Run Unit := modify fun w => { w with rest := { w.rest with events := w.rest.events.push e } }
def made (n : String) : Run Value := do
  let i := (← get).rest.names.size
  modify fun w => { w with rest := { w.rest with names := w.rest.names.push n } }
  return .other i
def name (w : World Held) : Value → String
  | .other i => w.rest.names[i]?.getD "?" | .int n => toString n | .bool b => if b then "True" else "False"
  | .pair a b => s!"({name w a}, {name w b})" | _ => "None"
def result (e : String) : Run Value := do note e; made e

def host : Host String Held where
  raised e := e.kind
  quiet _ := true
  load n := do note s!"load {n}"; made n
  kept _ _ _ := true
  still _ _ := true
  frame _ body := body .none
  put _ _ _ := pure ()
  whole _ := throw "whole"
  call f args := do let w ← get; result s!"{name w f}({", ".intercalate (args.map (name w))})"
  attr v n := do result s!"{name (← get) v}.{n}"
  item v k := do result s!"{name (← get) v}[{k}]"
  pick v k := do let w ← get; result s!"{name w v}[{name w k}]"
  append v x := do
    let w ← get
    note s!"{name w v}.append"
    note s!"{name w v}.append({name w x})"
  same a b _ := a == b
  bin o a b := do
    let w ← get
    result s!"{name w a} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {name w b}"
  rel r a b := do
    let w ← get
    let sign := match r with | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="
    let e := s!"{name w a} {sign} {name w b}"
    note e
    note s!"bool({e})"
    return e.length % 2 == 0

def out (f : Runtime Run Value → Value → Value → Value → Run Value) : IO Unit :=
  let w : World Held := ⟨⟨fun _ => none, 0, fun _ _ => rfl⟩, { names := #["a", "b", "c"] }⟩
  match (f host.runtime (.other 0) (.other 1) (.other 2)).run w with
  | .ok v w => IO.println ("; ".intercalate (w.rest.events.toList ++ [name w v]))
  | .error e _ => IO.println e
end Notes

def main : IO Unit := do
'''


class Noting:
    """An object that notes what is done with it, in `events`; `text` says how it was made."""
    def __init__(self, text, events):
        self.__dict__.update(text=text, events=events)

    def note(self, text):
        self.events.append(text)
        return Noting(text, self.events)

    def __getattr__(self, name):
        return self.note(f"{self.text}.{name}")

    def __getitem__(self, key):
        return self.note(f"{self.text}[{noted(key)}]")

    def __call__(self, *args):
        return self.note(f"{self.text}({', '.join(map(noted, args))})")

    def __bool__(self):
        self.note(f"bool({self.text})")
        return len(self.text) % 2 == 0

    __hash__ = None


def noted(x):
    return f"({', '.join(map(noted, x))})" if isinstance(x, tuple) else x.text if isinstance(x, Noting) else str(x)


for method, sign in dict(add="+", sub="-", mul="*", lt="<", le="<=", gt=">", ge=">=", eq="==", ne="!=").items():
    setattr(Noting, f"__{method}__", lambda a, b, sign=sign: a.note(f"{a.text} {sign} {noted(b)}"))


class Globals(dict):
    """The globals of a function: a read of one is noted, and gives an object that notes."""
    def __getitem__(self, name):
        self.events.append(f"load {name}")
        return Noting(name, self.events)


def random_program(r, name):
    """A function in the subset. Every operand on the left is an object that notes: an integer would run no method."""
    held = ["a", "b", "c"]

    def exp(depth):
        k = r.randrange(13) if depth else 0
        if k < 2:
            return r.choice(held)
        if k == 2:
            return f"{exp(depth - 1)}.{r.choice('xyz')}"
        if k == 3:
            return f"{exp(depth - 1)}[{r.choice('xyz')!r}]"
        if k == 4:
            return f"len({exp(depth - 1)})"
        if k < 7:
            first = exp(depth - 1)
            return f"weighted({first})" if k == 5 else f"above({first}, {r.choice([exp(depth - 1), '3'])})"
        if k == 9:
            return f"{exp(depth - 1)}[{r.choice([exp(depth - 1), '4'])}]"
        if k == 10:
            return f"{exp(depth - 1)}.{r.choice('xyz')}({', '.join(exp(depth - 1) for _ in range(r.randrange(3)))})"
        if k == 11:
            return f"logged({exp(depth - 1)}, {r.choice([exp(depth - 1), '3'])})"
        if k == 12:
            return f"other({', '.join(exp(depth - 1) for _ in range(r.randrange(3)))})"
        return f"({exp(depth - 1)} {r.choice('+-*')} {r.choice([exp(depth - 1), '2'])})"

    def body(depth, pad):
        lines = []
        for _ in range(r.randint(2, 4)):
            k = r.randrange(5 if depth else 4)
            if k == 0:
                lines.append(f"{exp(3)}.append({r.choice(held)})")
            elif k == 1:
                lines.append(exp(3))
            elif k < 4:
                e, x = exp(3), r.choice(["a", "b", "c", "t"])
                if x not in held and depth:
                    held.append(x)
                lines.append(f"{x if x in held else 'a'} = {e}")
            else:
                test = f"{exp(2)} {r.choice(['<', '<=', '>', '>=', '==', '!=', 'is', 'is not'])} {exp(2)}"
                lines += [f"if {test}:", *body(depth - 1, pad), "else:", *body(depth - 1, pad)]
        return ["    " + line for line in lines]
    return "\n".join([f"def {name}(a, b, c):", *body(1, 1), f"    return {exp(2)}, weighted({exp(2)})", ""])


def same_orders(s, count=12):
    """Programs of `random_program` do the same operations in the same order as in CPython."""
    r = random.Random(1)
    total = 0
    for _ in range(count):
        source = random_program(r, "f")
        info, code = split(s, (MODULE + source).encode(), "f")
        assert code, (source, info)
        env, events = {}, []
        exec(source, env)
        globals_ = Globals()
        globals_.events = events
        held = re.search(r"^-- (v0: .*)$", code, re.M)[1]
        assert held == ", ".join(f"v{i}: {x}" for i, x in enumerate(env["f"].__code__.co_varnames)), source
        said = types.FunctionType(env["f"].__code__, globals_)(*(Noting(x, events) for x in "abc"))
        run = run_program(code + NOTES + "  Notes.out PastaLean.User.Root.f\n", timeout=120)
        want = "; ".join([*events, noted(said)])
        assert run.ok and run.stdout.strip() == want, f"{source}CPython: {want}\nsplit:   {run}"
        total += len(events)
    return total


def imports(module):
    """The files of `module` and of all that it imports here."""
    found, todo = set(), [module]
    while todo:
        path = ROOT / (todo.pop().replace(".", "/") + ".lean")
        if path not in found and path.is_file():
            found.add(path)
            todo += re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(), re.M)
    return found


#: What a proof can use by its name or its syntax.
USED = re.compile(r"^(?:@\[.*?\] *)?(?:local |scoped |private )?(?:macro|syntax|elab|notation|infix|prefix|postfix|simproc|"
                  r"theorem(?! (?:\w+\.)?refusal_none)|lemma|instance)\w*\b.*", re.M)


def known_to_proofs():
    """The backend elaborates the proofs after `import PastaLean` alone. The files of the strict translation that it has
    besides, compiled, define nothing that a proof could need (`refusal_none` is about the check itself)."""
    only = [f for f in imports("PastaLean.Server") - imports("PastaLean") if "Strict" in f.parts]
    assert {f.name for f in only} == {"Task.lean", "SplitTask.lean", "CallsTask.lean", "BlocksTask.lean"}, only
    for file in only:
        assert not (lost := USED.findall(file.read_text())), (file.name, lost)
    # the tactics that these files quote, each known there
    words = {w for f in only for w in re.findall(r"\b\w+_simp\b|\bstrict_same\b(?=[;)\s])", f.read_text())}
    run = run_program("import PastaLean\n" + "".join(
        f"example : True := by first | {w} | trivial\n" for w in sorted(words)) + "def main : IO Unit := pure ()\n", timeout=60)
    assert run.ok and "split_simp" in words, (words, run)


def main():
    known_to_proofs()
    count = 0
    with Session(mode="run", best_effort=False) as s:
        for name, source in SPLIT.items():
            info, code = split(s, (MODULE + source).encode(), name)
            assert code, info
            assert " ".join(k for k, _ in info["certificate"]["regions"]) == REGIONS[name], info["certificate"]["regions"]
            assert set(info["proved"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
            assert "compiled Lean" in info["remark"]
            count += runs(name, code)
            altered = {"mixed": ALTERED, "early": ALTERED_EARLY, "ledger": ALTERED_LEDGER, "sums": ALTERED_SUMS}.get(name, {})
            module = ast.parse(MODULE + source)
            kept = {n.name for n in module.body if isinstance(n, ast.FunctionDef)}
            ir = s.to_json_ir(outline(module, kept)) if altered else None  # as `split` gives it to the backend
            for what, changes in altered.items():
                wrong = code
                for old, new in changes:
                    assert old in wrong, (what, old)
                    wrong = wrong.replace(old, new) if what == "i for i + 1" else wrong.replace(old, new, 1)
                verdict = s.certify(ir, info["certificate"], wrong)
                assert verdict["result"] and not verdict["accepted"] and verdict["stage"] == "emitted", (what, verdict)
            for what, change in {"mixed": FORGED, "ledger": FORGED_LEDGER, "sums": FORGED_SUMS}.get(name, {}).items():
                forged = copy.deepcopy(info["certificate"])
                change(forged)
                verdict = s.certify(ir, forged, code)
                assert verdict["result"] and not verdict["accepted"] and verdict["stage"] == "certificate", (what, verdict)
                assert verdict["why"] == what, (what, verdict)
        orders = same_orders(s)
        # a statement that is not translated, in another function and in the module
        other = "def other():\n    global weighted\n    weighted = 1\n    yield\n\n\n"
        assert split(s, (MODULE + other + SPLIT["mixed"]).encode(), "mixed")[1]
        info, code = split(s, (MODULE + other + SPLIT["mixed"]).encode(), "other")
        assert code is None and info["reason"] == "outside", info
        for before, source, part in REFUSED:
            info, code = split(s, (MODULE + before + source).encode(), "f")
            assert code is None and part in str(info.get("detail")) + str(info.get("error")), (source, info)
    print(f"{len(SPLIT)} programs split and proved, {count} runs as CPython; {orders} operations of programs made at "
          f"random in the same order; {sum(map(len, (ALTERED, ALTERED_EARLY, ALTERED_LEDGER, ALTERED_SUMS)))} altered programs, "
          f"{len(FORGED) + len(FORGED_LEDGER) + len(FORGED_SUMS)} forged certificates and {len(REFUSED)} programs refused")


if __name__ == "__main__":
    main()
