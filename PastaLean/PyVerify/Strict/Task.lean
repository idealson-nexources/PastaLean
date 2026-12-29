import Lean
import PastaLean.PyVerify.Strict.Lists

/-!
# Strict translation — the task `certify`

Takes the IR of a module, a certificate and the emitted Lean. Accepts only if
1. the IR is one function of the fragment, read here and not by the caller;
2. the certificate passes `check`;
3. the emitted text elaborates, and the kernel accepts, for its own definition `f`,
   `∀ x₀ …, f x₀ … = Fn.run fn [x₀, …]` (heap), `Fn.value fn [x₀, …]` (value) or `Flow.value fn [x₀, …]`
   (integer function with branches, locals or loops); with lists besides, `Lists.Prog.value fn [x₀, …] =
   .ok (f x₀ …)` (value: no index is outside of its list) or `f x₀ … = Lists.Prog.run fn [x₀, …]` (heap).
The caller (`src/strict.py`) only proposes: what it says wrong is refused.
-/
set_option autoImplicit false

namespace PastaLean.Strict
open Lean Meta Elab

deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Place
deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Append
deriving instance Lean.ToExpr for Exit
deriving instance Lean.ToExpr for Fn
deriving instance Lean.ToExpr for Arith
deriving instance Lean.ToExpr for Rel
deriving instance Lean.ToExpr for Cond
deriving instance Lean.ToExpr for Block
deriving instance Lean.ToExpr for Flow
deriving instance Lean.ToExpr for Lists.Term
deriving instance Lean.ToExpr for Lists.Test
deriving instance Lean.ToExpr for Lists.Source
deriving instance Lean.ToExpr for Lists.Block
deriving instance Lean.ToExpr for Lists.Prog

/-! ## The function in the IR -/

abbrev Read := Except String

private def kind (j : Json) : String := (j.getObjValAs? String "node_type").toOption.getD ""
private def field (j : Json) (k : String) : Json := j.getObjValD k
private def text (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
private def items (j : Json) (k : String) : Array Json := (j.getObjValAs? (Array Json) k).toOption.getD #[]
private def isEmpty : Json → Bool
  | .null => true | .arr a => a.isEmpty | .obj o => o.toList.isEmpty | _ => false

/-- Names whose meaning the fragment fixes. A function or a parameter with such a name captures it. -/
def fixedNames : List String := ["len", "int", "list", "range", "ValueError"]

def readTy (j : Json) : Read Ty :=
  let isList (j : Json) := kind j == "Subscript" && text (field j "value") "id" == "list"
  let isInt (j : Json) := kind j == "Name" && text j "id" == "int"
  if isInt j then .ok .int
  else if isList j && isInt (field j "slice") then .ok .ints
  else if isList j && isList (field j "slice") && isInt (field (field j "slice") "slice") then .ok .rows
  else .error "type"

def readNat (j : Json) : Read Nat :=
  match kind j, field j "value" with
  | "Constant", .num ⟨.ofNat n, 0⟩ => .ok n
  | _, _ => .error "constant"

structure Scope where
  names : Array String
  types : Array Ty

def Scope.find (s : Scope) (j : Json) : Read (Nat × Ty) := do
  unless kind j == "Name" do throw "variable"
  match s.names.idxOf? (text j "id") with
  | some i => return (i, s.types[i]!)
  | none => throw s!"unbound name {text j "id"}"

/-- `xs` or `rows[k]`. -/
def readPlace (s : Scope) (j : Json) : Read Place := do
  if kind j == "Subscript" then
    match ← s.find (field j "value") with
    | (x, .rows) => return .edge x (← readNat (field j "slice"))
    | _ => throw "subscript of another type"
  else match ← s.find j with
    | (x, .ints) => return .param x
    | _ => throw "not a list of integers"

private def plainCall (j : Json) : Read Json := do
  unless kind j == "Call" && isEmpty (field j "keywords") do throw "call"
  let #[a] := items j "args" | throw "call"
  return a

partial def readExpr (s : Scope) (j : Json) : Read Expr := do
  match kind j with
  | "Constant" => return .lit (← readNat j)
  | "Name" =>
    match ← s.find j with
    | (x, .int) => return .var x
    | _ => throw "a list where an integer is expected"
  | "UnaryOp" =>
    unless text j "op" == "neg" do throw s!"operator {text j "op"}"
    return .neg (← readExpr s (field j "operand"))
  | "BinOp" =>
    let o ← match text j "op" with
      | "add" => pure Op.add | "sub" => pure Op.sub | "mul" => pure Op.mul
      | o => throw s!"operator {o}"
    return .bin o (← readExpr s (field j "left")) (← readExpr s (field j "right"))
  | "Call" =>
    let a ← plainCall j
    unless kind (field j "func") == "Name" && text (field j "func") "id" == "len" do throw "call"
    if kind a == "Name" then
      if let (x, .rows) ← s.find a then return .rowCount x
    return .len (← readPlace s a)
  | k => throw s!"expression {k}"

def readAppend (s : Scope) (j : Json) : Read Append := do
  unless kind j == "Expr" do throw s!"statement {kind j}"
  let call := field j "value"
  let a ← plainCall call
  let f := field call "func"
  unless kind f == "Attribute" && text f "attr" == "append" do throw "method"
  return ⟨← readPlace s (field f "value"), ← readExpr s a⟩

def readExit (s : Scope) (j : Json) : Read Exit := do
  match kind j with
  | "Return" => return .ret (← readExpr s (field j "value"))
  | "Raise" =>
    unless isEmpty (field j "cause") do throw "cause of an exception"
    let a ← plainCall (field j "exc")
    let f := field (field j "exc") "func"
    unless kind f == "Name" && text f "id" == "ValueError" do throw "exception"
    match kind a, field a "value" with
    | "Constant", .str m => return .raise m
    | _, _ => throw "message"
  | k => throw s!"statement {k}"

structure Head where
  name : String
  names : Array String
  types : Array Ty
  body : List Json
  returns : Json

/-- The function that the module consists of. -/
def readHead (ir : Json) : Read Head := do
  let #[f] := items ir "body" | throw "single-function-required"
  unless kind ir == "Module" && kind f == "FunctionDef" do throw "single-function-required"
  let a := field f "args"
  for (j, k) in [(a, "posonlyargs"), (a, "vararg"), (a, "kwonlyargs"), (a, "kw_defaults"), (a, "kwarg"),
      (a, "defaults"), (f, "decorator_list"), (f, "type_params")] do
    unless isEmpty (field j k) do throw s!"signature: {k}"
  let args := items a "args"
  let names := args.map (text · "arg")
  let name := text f "name"
  for n in names.push name do
    if fixedNames.contains n then throw s!"name-capture: {n}"
  if (names.push name).toList.eraseDups.length != names.size + 1 then throw "name-capture: twice the same name"
  return ⟨name, names, ← args.mapM fun j => readTy (field j "annotation"), (items f "body").toList, field f "returns"⟩

private def isInt (j : Json) : Bool := kind j == "Name" && text j "id" == "int"

/-- A straight function on integers and lists. -/
def readFn (h : Head) : Read Fn := do
  let s : Scope := ⟨h.names, h.types⟩
  let last :: init := h.body.reverse | throw "empty body"
  let ends := kind last != "Expr"
  let exit ← if ends then readExit s last else pure .none
  let body ← (if ends then init.reverse else h.body).mapM (readAppend s)
  unless (match exit with
    | .ret _ => isInt h.returns
    | _ => kind h.returns == "Constant" && isEmpty (field h.returns "value")) do throw "return type"
  return ⟨h.types.toList, body, exit⟩

/-! ### Branches, locals and loops -/

/-- The names bound so far in the text; the position is the slot. Whether a path has bound a name is the
matter of `Block.ends`. -/
abbrev Bind := StateT (Array String) Read

partial def readArith (j : Json) : Bind Arith := do
  match kind j with
  | "Constant" => return .lit (← readNat j)
  | "Name" => match (← get).idxOf? (text j "id") with
    | some x => return .var x
    | none => throw s!"unbound name {text j "id"}"
  | "UnaryOp" =>
    unless text j "op" == "neg" do throw s!"operator {text j "op"}"
    return .neg (← readArith (field j "operand"))
  | "BinOp" => return .bin (← readOp j) (← readArith (field j "left")) (← readArith (field j "right"))
  | k => throw s!"expression {k}"
where readOp (j : Json) : Bind Op := match text j "op" with
  | "add" => pure .add | "sub" => pure .sub | "mul" => pure .mul | o => throw s!"operator {o}"

def readCond (j : Json) : Bind Cond := do
  unless kind j == "Compare" do throw s!"condition {kind j}"
  return ⟨← readRel j, ← readArith (field j "left"), ← readArith (field j "right")⟩
where readRel (j : Json) : Bind Rel := match text j "op" with
  | "lt" => pure .lt | "le" => pure .le | "gt" => pure .gt | "ge" => pure .ge
  | "eq" => pure .eq | "ne" => pure .ne | o => throw s!"comparison {o}"

/-- The slot of a target; `f` is the name of the function. -/
def bindSlot (f : String) (j : Json) : Bind Nat := do
  unless kind j == "Name" do throw "target"
  let n := text j "id"
  if n == f || fixedNames.contains n then throw s!"name-capture: {n}"
  match (← get).idxOf? n with
  | some x => return x
  | none => modifyGet fun names => (names.size, names.push n)

partial def readBlock (f : String) : List Json → Bind Block
  | [] => return .done
  | j :: rest => do
    match kind j with
    | "Pass" => readBlock f rest
    | "Return" =>
      unless rest.isEmpty do throw "code after return"
      return .ret (← readArith (field j "value"))
    | "Assign" =>
      unless isEmpty (field j "_decl_ty") || isInt (field j "_decl_ty") do throw "type of a local"
      let e ← readArith (field j "value")
      let x ← bindSlot f (field j "target")
      return .set x e (← readBlock f rest)
    | "AugAssign" =>
      let left ← readArith (field j "target")
      let .var x := left | throw "target"
      let e ← readArith (field j "value")
      return .set x (.bin (← readArith.readOp j) left e) (← readBlock f rest)
    | "If" =>
      let c ← readCond (field j "test")
      let yes ← readBlock f (items j "body").toList
      let no ← readBlock f (items j "orelse").toList
      return .ite c yes no (← readBlock f rest)
    | "For" =>
      let r := field j "iter"
      unless kind r == "Range" && text (field r "func") "id" == "range" && isEmpty (field r "keywords")
        && isEmpty (field j "orelse") do throw "loop"
      let #[n] := items r "args" | throw "range with a start"
      let n ← readArith n
      let i ← bindSlot f (field j "target")
      let body ← readBlock f (items j "body").toList
      return .loop i n body (← readBlock f rest)
    | k => throw s!"statement {k}"

def readFlow (h : Head) : Read Flow := do
  unless h.types.all (· == .int) && isInt h.returns do throw "type"
  let (body, _) ← (readBlock h.name h.body).run h.names
  return ⟨h.types.size, body⟩

/-! ### Lists with branches, locals and loops -/

def slotOf (j : Json) : Bind Nat := do
  unless kind j == "Name" do throw s!"a name where {kind j} is"
  match (← get).idxOf? (text j "id") with
  | some x => return x
  | none => throw s!"unbound name {text j "id"}"

partial def readTerm (j : Json) : Bind Lists.Term := do
  match kind j with
  | "Constant" => return .lit (← readNat j)
  | "Name" => return .var (← slotOf j)
  | "UnaryOp" =>
    unless text j "op" == "neg" do throw s!"operator {text j "op"}"
    return .neg (← readTerm (field j "operand"))
  | "BinOp" => return .bin (← readArith.readOp j) (← readTerm (field j "left")) (← readTerm (field j "right"))
  | "Call" =>
    let a ← plainCall j
    unless kind (field j "func") == "Name" && text (field j "func") "id" == "len" do throw "call"
    return .len (← slotOf a)
  | "Subscript" => return .item (← slotOf (field j "value")) (← readTerm (field j "slice"))
  | k => throw s!"expression {k}"

def isInts (j : Json) : Bool := match readTy j with | .ok .ints => true | _ => false

partial def readListBlock (f : String) : List Json → Bind Lists.Block
  | [] => return .done
  | j :: rest => do
    match kind j with
    | "Pass" => readListBlock f rest
    | "Return" =>
      unless rest.isEmpty do throw "code after return"
      return .ret (← readTerm (field j "value"))
    | "Assign" =>
      let v := field j "value"
      let ty := field j "_decl_ty"
      if kind v == "List" then
        unless isEmpty ty || isInts ty do throw "type of a local"
        let as ← (items v "elts").toList.mapM readTerm
        return .new (← bindSlot f (field j "target")) as (← readListBlock f rest)
      unless isEmpty ty || isInt ty do throw "type of a local"
      let e ← readTerm v
      return .set (← bindSlot f (field j "target")) e (← readListBlock f rest)
    | "AugAssign" =>
      let x ← slotOf (field j "target")
      let e ← readTerm (field j "value")
      return .set x (.bin (← readArith.readOp j) (.var x) e) (← readListBlock f rest)
    | "Expr" =>
      let call := field j "value"
      let a ← plainCall call
      let m := field call "func"
      unless kind m == "Attribute" && text m "attr" == "append" do throw "method"
      return .push (← slotOf (field m "value")) (← readTerm a) (← readListBlock f rest)
    | "If" =>
      let c ← readTest (field j "test")
      let yes ← readListBlock f (items j "body").toList
      let no ← readListBlock f (items j "orelse").toList
      return .ite c yes no (← readListBlock f rest)
    | "For" =>
      unless isEmpty (field j "orelse") do throw "loop"
      let src ← readSrc (field j "iter")
      let i ← bindSlot f (field j "target")
      let body ← readListBlock f (items j "body").toList
      return .loop i src body (← readListBlock f rest)
    | k => throw s!"statement {k}"
where
  readTest (j : Json) : Bind Lists.Test := do
    unless kind j == "Compare" do throw s!"condition {kind j}"
    return ⟨← readCond.readRel j, ← readTerm (field j "left"), ← readTerm (field j "right")⟩
  readSrc (r : Json) : Bind Lists.Source := do
    if kind r == "Name" then return .items (← slotOf r)
    unless kind r == "Range" && text (field r "func") "id" == "range" && isEmpty (field r "keywords") do throw "loop"
    let #[n] := items r "args" | throw "range with a start"
    return .range (← readTerm n)

def readProg (h : Head) : Read Lists.Prog := do
  let unit := kind h.returns == "Constant" && isEmpty (field h.returns "value")
  unless unit || isInt h.returns do throw "type"
  let (body, _) ← (readListBlock h.name h.body).run h.names
  return ⟨h.types.toList, body, unit⟩

/-! ## The certificate, as JSON -/

def Place.toJson : Place → Json | .param x => .arr #[x] | .edge x k => .arr #[x, k]
def Fact.toJson : Fact → Json
  | .exactInt x => .arr #["exact-int", x] | .intList x => .arr #["live-int-list", x]
  | .rowList x => .arr #["live-list-of-int-lists", x] | .edges x n => .arr #["at-least-edges", x, n]
  | .builtinRange => .arr #["builtin-range"] | .builtinLen => .arr #["builtin-len"] | .builtinValueError => .arr #["builtin-ValueError"]
  | .appendSucceeds => .arr #["append-succeeds"] | .newUnobserved => .arr #["allocation-unobserved"]
def Mode.toJson : Mode → Json | .value => "value" | .heap => "heap"

def readPlaceJson : Json → Read Place
  | .arr #[x] => return .param (← x.getNat?)
  | .arr #[x, k] => return .edge (← x.getNat?) (← k.getNat?)
  | _ => .error "place"

def readFact (j : Json) : Read Fact := do
  let .arr a := j | throw "fact"
  let #[some k, x, n] := #[a[0]?, a[1]?, a[2]?] | throw "fact"
  let f ← match k, x, n with
    | "exact-int", some x, none => return .exactInt (← x.getNat?)
    | "live-int-list", some x, none => return .intList (← x.getNat?)
    | "live-list-of-int-lists", some x, none => return .rowList (← x.getNat?)
    | "at-least-edges", some x, some n => return .edges (← x.getNat?) (← n.getNat?)
    | "builtin-len", none, _ => pure .builtinLen
    | "builtin-range", none, _ => pure .builtinRange
    | "builtin-ValueError", none, _ => pure .builtinValueError
    | "append-succeeds", none, _ => pure .appendSucceeds
    | "allocation-unobserved", none, _ => pure .newUnobserved
    | _, _, _ => throw s!"unknown fact {j.compress}"
  return f

def readCertificate (j : Json) : Read Certificate := do
  let list {α : Type} (k : String) (f : Json → Read α) : Read (List α) := do
    let .arr a := field j k | throw k
    return (← a.mapM f).toList
  let mode ← match text j "mode" with
    | "value" => pure Mode.value | "heap" => pure Mode.heap | _ => throw "mode"
  return ⟨mode, ← list "facts" readFact, ← list "reads" readPlaceJson, ← list "writes" readPlaceJson⟩

/-- The body with the parameters numbered. The proposer writes it from CPython's tree, this file from the
IR: a difference between the two readings is a refusal. -/
def Place.text : Place → String | .param x => s!"v{x}" | .edge x k => s!"v{x}[{k}]"

def Expr.text : Expr → String
  | .lit n => toString n | .var x => s!"v{x}" | .neg a => s!"(-{a.text})"
  | .bin o a b => s!"({a.text} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text})"
  | .len p => s!"len({p.text})" | .rowCount x => s!"len(v{x})"

def Fn.text (fn : Fn) : String :=
  "; ".intercalate (fn.body.map (fun s => s!"{s.place.text}.append({s.item.text})") ++
    match fn.exit with | .ret e => [s!"return {e.text}"] | .raise m => [s!"raise ValueError {m}"] | .none => [])

def Arith.text : Arith → String
  | .lit n => toString n | .var x => s!"v{x}" | .neg a => s!"(-{a.text})"
  | .bin o a b => s!"({a.text} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text})"

def Rel.text : Rel → String | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def Block.text : Block → String
  | .done => ""
  | .ret e => s!"return {e.text}; "
  | .set x e rest => s!"v{x} = {e.text}; {rest.text}"
  | .ite c a b rest => s!"if {c.left.text} {c.rel.text} {c.right.text} [ {a.text}] else [ {b.text}]; {rest.text}"
  | .loop i n body rest => s!"for v{i} in range({n.text}) [ {body.text}]; {rest.text}"

namespace Lists

def Term.text : Term → String
  | .lit n => toString n | .var x => s!"v{x}" | .neg a => s!"(-{a.text})"
  | .bin o a b => s!"({a.text} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text})"
  | .len x => s!"len(v{x})" | .item x k => s!"v{x}[{k.text}]"

def Block.text : Block → String
  | .done => ""
  | .ret e => s!"return {e.text}; "
  | .set x e rest => s!"v{x} = {e.text}; {rest.text}"
  | .new x as rest => s!"v{x} = [{", ".intercalate (as.map Term.text)}]; {rest.text}"
  | .push x e rest => s!"v{x}.append({e.text}); {rest.text}"
  | .ite c a b rest => s!"if {c.left.text} {c.rel.text} {c.right.text} [ {a.text}] else [ {b.text}]; {rest.text}"
  | .loop i src body rest =>
    s!"for v{i} in {match src with | .range n => s!"range({n.text})" | .items x => s!"v{x}"} [ {body.text}]; {rest.text}"

def Prog.refusal (fn : Prog) (c : Certificate) : Option String :=
  if !fn.closed then some "unbound-name-or-end-without-return"
  else if c.reads != fn.reads then some "reads"
  else if c.writes != fn.writes then some "writes"
  else if c.facts != fn.needs then some "facts"
  else if c.mode == .value && !fn.pure then some "observable-state-requires-heap"
  else if c.mode == .heap && fn.body.loops false then some "loop-in-heap-mode"
  else if c.mode == .heap && fn.body.terms.any (·.indexes) then some "index-in-heap-mode"
  else none

theorem Prog.refusal_none {fn : Prog} {c : Certificate} (h : fn.refusal c = none) : fn.check c = true := by
  simp only [Prog.refusal] at h
  repeat (split at h; · simp at h)
  rcases hm : c.mode <;> simp_all [Prog.check, Prog.plainHeap]

end Lists

/-- The first rule that the certificate breaks; `none` exactly when it passes (`refusal_none`). -/
def refusal (fn : Fn) (c : Certificate) : Option String :=
  if !fn.typed then some "ill-typed"
  else if c.reads != fn.reads then some "reads"
  else if c.writes != fn.writes then some "writes"
  else if !(c.mode == .heap || fn.pure) then some "observable-state-requires-heap"
  else if c.facts != fn.needs then some "facts"
  else none

theorem refusal_none {fn : Fn} {c : Certificate} (h : refusal fn c = none) : check fn c = true := by
  simp only [refusal] at h
  split at h <;> [simp at h; split at h <;> [simp at h; split at h <;> [simp at h; split at h <;>
    [simp at h; split at h <;> [simp at h; skip]]]]]
  by_cases hm : c.mode = .heap <;> simp_all [check]

/-- The same for a function with branches, locals or loops. -/
def Flow.refusal (fn : Flow) (c : Certificate) : Option String :=
  if fn.body.ends (List.range fn.arity) != .returned then some "unbound-name-or-end-without-return"
  else if c.mode != .value then some "mode"
  else if !c.reads.isEmpty then some "reads"
  else if !c.writes.isEmpty then some "writes"
  else if c.facts != fn.needs then some "facts"
  else none

theorem Flow.refusal_none {fn : Flow} {c : Certificate} (h : fn.refusal c = none) : fn.check c = true := by
  simp only [Flow.refusal] at h
  repeat (split at h; · simp at h)
  simp_all [Flow.check]

/-! ## The emitted loops -/

open Lean.Elab.Tactic in
/-- The slots that a block assigns, in order and once. -/
partial def Block.assigned : Block → List Nat
  | .done | .ret _ => []
  | .set x _ rest => insertSorted x rest.assigned
  | .ite _ a b rest => (a.assigned ++ b.assigned ++ rest.assigned).foldr insertSorted []
  | .loop i _ body rest => (i :: body.assigned ++ rest.assigned).foldr insertSorted []
where insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x < y then x :: y :: l else if x = y then y :: l else y :: insertSorted x l

def Block.loopList : Block → List (Nat × List Nat)
  | .done | .ret _ => []
  | .set _ _ rest => rest.loopList
  | .ite _ a b rest => a.loopList ++ b.loopList ++ rest.loopList
  | .loop i _ body rest => (i, body.assigned) :: rest.loopList

private def sublists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, x :: l => (sublists n l).map (x :: ·) ++ sublists (n + 1) l

/-- The applications of `c` to `arity` arguments in `e` that contain no other one and no bound variable. -/
private def innermost (c : Name) (arity : Nat) (e : Lean.Expr) : Array Lean.Expr := Id.run do
  let mut found := #[]
  let mut seen : Std.HashSet Lean.Expr := {}
  let mut todo := #[e]
  while h : todo.size > 0 do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOf c && e.getAppNumArgs ≥ arity then
      -- `turns` gives a function: the slot that is read is one argument more.
      let e := mkAppN e.getAppFn (e.getAppArgs.extract 0 arity)
      unless e.hasLooseBVars || e.getAppArgs.any (·.containsConst (· == c)) || found.contains e do
        found := found.push e
    todo := match e with
      | .app .. => (todo ++ e.getAppArgs).push e.getAppFn
      | .lam _ t b _ | .forallE _ t b _ => (todo.push t).push b
      | .letE _ t v b _ => ((todo.push t).push v).push b
      | .mdata _ b | .proj _ _ b => todo.push b
      | _ => todo
  return found

/-- A tactic that recovers from an error only logs it, and leaves a `sorry`. -/
private def noError : CoreM Unit := do
  for m in (← get).messages.toList do
    if m.severity == .error then throwError "{← m.data.toString}"

/-- How many outer names the state of a loop has. -/
private partial def width (t : Lean.Expr) : Nat :=
  match t.getAppFnArgs with | (``Prod, #[_, b]) => width b + 1 | _ => 1

open Lean.Elab.Tactic in
/-- Replaces one loop of the emitted program and the one of the source by two states, of which `loop_same`
says that the slots `kept` hold the components and that the others not in `touched` have not moved.
Which slots the state holds is a guess: a wrong one does not pass the step. -/
def replaceLoop (emitted source : Lean.Expr) (touched kept : List Nat) : TacticM Unit := Term.withoutErrToSorry <| withoutRecover <| withMainContext do
  let #[_, i, _, env] := source.getAppArgs | throwError "loop"
  let args := emitted.getAppArgs
  let s := args[args.size - 2]!
  let quoteNat (n : Nat) := Syntax.mkNumLit (toString n)
  let st := mkIdent `s
  let e := mkIdent `e
  let rec parts : Term → List Nat → TacticM Term
    | _, [] => `(True)
    | t, [k] => `($e $(quoteNat k) = $t)
    | t, k :: rest => do `($e $(quoteNat k) = ($t).1 ∧ $(← parts (← `(($t).2)) rest))
  let slots : TSyntaxArray `term := (touched.map fun k => ⟨quoteNat k⟩).toArray
  let env' ← Term.exprToSyntax env
  let start ← Term.exprToSyntax s
  let type ← Term.exprToSyntax (← inferType s)
  let i' ← Term.exprToSyntax i
  let l ← Term.exprToSyntax emitted
  let r ← Term.exprToSyntax source
  evalTactic (← `(tactic| (
    have key := loop_same (f := $(← Term.exprToSyntax args[args.size - 1]!)) (i := $i') (s := $start) (e := $env')
      (n := $(← Term.exprToSyntax source.getAppArgs[2]!)) (step := $(← Term.exprToSyntax source.getAppArgs[0]!))
      (fun ($st : $type) ($e : Env) =>
        (∀ k, k ∉ ([$slots,*] : List Nat) → $e k = $env' k) ∧ $(← parts st kept))
      (by refine ⟨fun _ _ => rfl, ?_⟩; first | exact trivial | (try flow_simp) <;> first | done | (repeat' constructor) <;> rfl)
      (by
        intro j s e ⟨same, now⟩
        try flow_simp
        try split_ifs
        all_goals try flow_simp
        all_goals try contradiction
        all_goals first
          | done
          | (refine ⟨fun k hk => ?_, ?_⟩
             · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
               simp [Env.set_apply, Env.of_apply, hk, same k]
             · (repeat' constructor) <;> first | rfl | simp_all | omega)))))
  noError
  evalTactic (← `(tactic| (
    generalize $l = s at key ⊢
    generalize $r = e at key ⊢
    obtain ⟨same, now⟩ := key
    try flow_simp)))

open Lean.Elab.Tactic in
/-- A loop of the source whose result is not read: the emitted program has lost its own to the simplifier. -/
def dropLoop (source : Lean.Expr) (touched : List Nat) : TacticM Unit :=
  Term.withoutErrToSorry <| withoutRecover <| withMainContext do
    let args ← source.getAppArgs.mapM fun e => (Term.exprToSyntax e : TermElabM Term)
    let slots : TSyntaxArray `term := (touched.map fun k => ⟨Syntax.mkNumLit (toString k)⟩).toArray
    evalTactic (← `(tactic| (
      have same := turns_keep (step := $(args[0]!)) (i := $(args[1]!)) [$slots,*] (by
        intro j e k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        try flow_simp
        try split_ifs
        all_goals simp [Env.set_apply, hk]) $(args[2]!) $(args[3]!)
      generalize $(← Term.exprToSyntax source) = e at same ⊢
      try flow_simp)))
    noError

open Lean.Elab.Tactic in
/-- The goal is `body of f = Flow.value fn [x₀, …]`, simplified. The loops are replaced one after the other,
each side of a branch by itself, since the same loop may start there from two states. -/
partial def closeFlow (fn : Flow) (fuel : Nat) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let goal ← instantiateMVars (← getMainTarget)
  let sources := innermost ``turns 4 goal
  if sources.isEmpty then
    evalTactic (← `(tactic| first | done | rfl | (split_ifs <;> first | rfl | simp_all | omega)))
    return
  if fuel = 0 then throwError "too many loops"
  let known (e : Lean.Expr) := !e.containsConst fun c => c == ``turns || c == ``ForIn.forIn
  if let some choice := (innermost ``ite 5 goal ++ (goal.find? fun e =>
      e.isAppOfArity ``ite 5 && !e.hasLooseBVars && known e.getAppArgs[1]!).toArray).find? fun e =>
        known e.getAppArgs[1]! && !known (mkAppN e.getAppFn (e.getAppArgs.extract 3 5)) then
    withMainContext do
      let c ← Term.exprToSyntax choice.getAppArgs[1]!
      evalTactic (← `(tactic| by_cases side : $c <;> try flow_simp))
      for g in (← getUnsolvedGoals) do
        setGoals [g]
        closeFlow fn (fuel - 1)
      setGoals []
    return
  let done ← withMainContext do
    for source in sources do
      for loop in innermost ``ForIn.forIn (← getConstInfo ``ForIn.forIn).type.getForallArity goal do
        let n := width (← inferType loop.getAppArgs[loop.getAppNumArgs - 2]!)
        for (i, assigned) in fn.body.loopList.eraseDups do
          unless source.getAppArgs[1]!.nat? == some i || source.getAppArgs[1]! == mkNatLit i do continue
          for kept in sublists n assigned do
            let saved ← saveState
            try
              replaceLoop loop source (i :: assigned) kept
              return true
            catch _ => saved.restore
      for (i, assigned) in fn.body.loopList.eraseDups do
        unless source.getAppArgs[1]!.nat? == some i || source.getAppArgs[1]! == mkNatLit i do continue
        let saved ← saveState
        try
          dropLoop source (i :: assigned)
          return true
        catch _ => saved.restore
    return false
  unless done do throwError "a loop of the emitted program is not the one of the source"
  closeFlow fn (fuel - 1)

/-! ### Loops on lists -/

namespace Lists

/-- The slots that a block binds, integers and lists. -/
def Block.binds : Block → List Nat × List Nat
  | .done | .ret _ => ([], [])
  | .set x _ rest => (rest.binds.1.insert x, rest.binds.2)
  | .new x _ rest | .push x _ rest => (rest.binds.1, rest.binds.2.insert x)
  | .ite _ a b rest => (a.binds.1 ∪ b.binds.1 ∪ rest.binds.1, a.binds.2 ∪ b.binds.2 ∪ rest.binds.2)
  | .loop i _ body rest => ((body.binds.1 ∪ rest.binds.1).insert i, body.binds.2 ∪ rest.binds.2)

/-- The least and the greatest number of `append` to `x`; none if the block makes the list again. -/
def Block.grows (x : Nat) : Block → Option (Nat × Nat)
  | .done | .ret _ => some (0, 0)
  | .set _ _ rest => rest.grows x
  | .new y _ rest => if x = y then none else rest.grows x
  | .push y _ rest => (rest.grows x).map fun (a, b) => if x = y then (a + 1, b + 1) else (a, b)
  | .ite _ yes no rest => do
    let (a, b) ← yes.grows x
    let (c, d) ← no.grows x
    let (m, n) ← rest.grows x
    return (min a c + m, max b d + n)
  | .loop .. => none

def Block.loopList : Block → List (Nat × Block)
  | .done | .ret _ => []
  | .set _ _ rest | .new _ _ rest | .push _ _ rest => rest.loopList
  | .ite _ a b rest => a.loopList ++ b.loopList ++ rest.loopList
  | .loop i _ body rest => (i, body) :: rest.loopList

/-- The types in the state of a loop, in order; is it a list? -/
private partial def shape (t : Lean.Expr) : List Bool :=
  match t.getAppFnArgs with
  | (``MProd, #[a, b]) | (``Prod, #[a, b]) => a.isAppOf ``Array :: shape b
  | (``Array, _) => [true]
  | (``PUnit, _) => []
  | _ => [false]

/-- The ways to give the components of a state a slot of their type, all different. -/
private def guesses : List Bool → List Nat → List Nat → List (List Nat)
  | [], _, _ => [[]]
  | true :: s, xs, ls => ls.flatMap fun l => (guesses s xs (ls.erase l)).map (l :: ·)
  | false :: s, xs, ls => xs.flatMap fun x => (guesses s (xs.erase x) ls).map (x :: ·)

open Lean.Elab.Tactic in
/-- As `Strict.replaceLoop`, for `turns` on lists. Besides, a list that grows in the loop has at most and at
least as many items as the turns may add; `emitted = none` is a loop that the emitted program has lost. -/
def replaceLoop (emitted : Option Lean.Expr) (source : Lean.Expr) (body : Block) (guess : List Nat) :
    TacticM Unit := Term.withoutErrToSorry <| withoutRecover <| withMainContext do
  let #[step, i, js, env, lenv] := source.getAppArgs | throwError "loop"
  let quoteNat (n : Nat) := Syntax.mkNumLit (toString n)
  let e := mkIdent `e
  let l := mkIdent `l
  let t := mkIdent `t
  let env' ← Term.exprToSyntax env
  let lenv' ← Term.exprToSyntax lenv
  let one (c : TSyntax `term) (k : Nat) (isList : Bool) : TacticM (TSyntax `term) := do
    let k' := quoteNat k
    unless isList do return ← `($e $k' = $c)
    match body.grows k with
    | none => `($l $k' = ($c).toList)
    | some (a, b) => `($l $k' = ($c).toList ∧ ($lenv' $k').length + $t * $(quoteNat a) ≤ ($c).toList.length ∧
        ($c).toList.length ≤ ($lenv' $k').length + $t * $(quoteNat b))
  let rec parts : TSyntax `term → List (Nat × Bool) → TacticM (TSyntax `term)
    | _, [] => `(True)
    | c, [(k, b)] => one c k b
    | c, (k, b) :: rest => do `($(← one (← `(($c).1)) k b) ∧ $(← parts (← `(($c).2)) rest))
  let some i' := i.nat? <|> i.rawNatLit? | throwError "slot"
  let quoteList (ks : List Nat) : TacticM (TSyntax `term) := do
    let ks : TSyntaxArray `term := (ks.map fun k => ⟨quoteNat k⟩).toArray
    `(([$ks,*] : List Nat))
  let slots ← quoteList (body.binds.1.insert i')
  let lslots ← quoteList body.binds.2
  let (type, start, f) ← match emitted with
    | some loop => do
      let args := loop.getAppArgs
      let s := args[args.size - 2]!
      pure (← inferType s, ← Term.exprToSyntax s, ← Term.exprToSyntax args[args.size - 1]!)
    | none => do pure (mkConst ``Unit, ← `(()), ← `(fun _ _ => ForInStep.yield ()))
  let st := mkIdent `s
  let type' ← Term.exprToSyntax type
  let all ← parts st (guess.zip (if emitted.isSome then shape type else []))
  let now := mkIdent `now
  let close ← `(tactic| (
    (repeat' apply And.intro) <;> first | rfl | exact trivial | omega | (simp_all; done) | (simp_all; omega)))
  evalTactic (← `(tactic| (
    have key := loop_same (f := $f) (i := $(← Term.exprToSyntax i)) (s := $start) (e := $env') (l := $lenv')
      (items := $(← Term.exprToSyntax js)) (step := $(← Term.exprToSyntax step))
      (fun ($t : Nat) ($st : $type') ($e : Env) ($l : LEnv) =>
        (∀ k, k ∉ $slots → $e k = $env' k) ∧ (∀ k, k ∉ $lslots → $l k = $lenv' k) ∧ $all)
      (by
        refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
        try list_simp
        all_goals first | done | $close:tactic)
      (by
        intro t j hj s e l ⟨same, sameL, now⟩
        try replace hj := counted_get hj
        try list_simp at now
        try list_simp
        try split_ifs
        all_goals try list_simp
        all_goals first
          | (refine ⟨_, _, _, rfl, rfl, fun k hk => ?_, fun k hk => ?_, ?_⟩
             · try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
               simp [Env.set_apply, ints, hk, same k]
             · try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
               simp [LEnv.set_apply, lists, hk, sameL k]
             · try list_simp
               all_goals first | done | $close:tactic)
          | (exfalso; omega)
          | (exfalso; simp_all; done)
          | (exfalso; simp_all; omega))
    obtain ⟨e, l, ended, same, sameL, $now⟩ := key
    simp only [ended])))
  noError
  if let some loop := emitted then
    evalTactic (← `(tactic| generalize $(← Term.exprToSyntax loop) = s at $now:ident ⊢))
  evalTactic (← `(tactic| ((try list_simp at $now:ident); (try list_simp))))

open Lean.Elab.Tactic in
/-- The goal is `Prog.value fn [x₀, …] = .ok (body of f)`, simplified. -/
partial def closeValue (fn : Prog) (fuel : Nat) : TacticM Unit := do
  if (← getUnsolvedGoals).isEmpty then return
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let known (e : Lean.Expr) := !e.containsConst fun c => c == ``turns || c == ``ForIn.forIn
  if goal.isFalse || goal.eq?.any fun (_, left, _) => left.isAppOf ``Except.error then
    try evalTactic (← `(tactic| (exfalso; first | omega | (simp_all; done) | (simp_all; omega))))
    catch _ => throwError "an index is not proved to be within its list"
    return
  let sources := innermost ``turns 5 goal
  if fuel = 0 then throwError "too many branches or loops"
  if let some choice := goal.find? fun e =>
      e.isAppOfArity ``ite 5 && !e.hasLooseBVars && known e.getAppArgs[1]! then
    withMainContext do
      let c ← Term.exprToSyntax choice.getAppArgs[1]!
      evalTactic (← `(tactic| by_cases side : $c <;> try list_simp))
      for g in (← getUnsolvedGoals) do
        setGoals [g]
        closeValue fn (fuel - 1)
      setGoals []
    return
  if sources.isEmpty then
    evalTactic (← `(tactic| first | done | rfl | (simp_all; done) | (simp_all; omega)))
    return
  let done ← withMainContext do
    let loops := innermost ``ForIn.forIn (← getConstInfo ``ForIn.forIn).type.getForallArity goal
    for source in sources do
      for emitted in loops.map some |>.push none do
        for (i, body) in fn.body.loopList.eraseDups do
          unless (source.getAppArgs[1]!.nat? <|> source.getAppArgs[1]!.rawNatLit?) == some i do continue
          let guess ← match emitted with
            | none => pure [[]]
            | some loop => pure (guesses (shape (← inferType loop.getAppArgs[loop.getAppNumArgs - 2]!))
                body.binds.1 body.binds.2)
          for kept in guess do
            let saved ← saveState
            try
              replaceLoop emitted source body kept
              return true
            catch _ => saved.restore
    return false
  unless done do throwError "a loop of the emitted program is not proved to be the one of the source"
  closeValue fn (fuel - 1)

open Lean.Elab.Tactic in
/-- The goal is `body of f = Prog.run fn [x₀, …]`, simplified: the same steps in the same order, a branch
being split on both sides. -/
partial def closeHeap (fuel : Nat) : TacticM Unit := do
  for g in (← getUnsolvedGoals) do
    setGoals [g]
    if fuel = 0 then throwError "too many steps"
    let saved ← saveState
    try evalTactic (← `(tactic| with_reducible rfl)); continue catch _ => saved.restore
    evalTactic (← `(tactic| first
      | (split_ifs <;> try heap_simp)
      | (refine congrArg (Bind.bind _) (funext fun _ => ?_))))
    closeHeap (fuel - 1)
  setGoals []

end Lists

/-! ## The theorem on the emitted definition -/

inductive Source | line (fn : Fn) | flow (fn : Flow) | lists (fn : Lists.Prog)

def Source.text : Source → String | .line fn => fn.text | .flow fn => fn.body.text | .lists fn => fn.body.text
def Source.refusal : Source → Certificate → Option String
  | .line fn, c => Strict.refusal fn c | .flow fn, c => fn.refusal c | .lists fn, c => fn.refusal c
def Source.repr : Source → String
  | .line fn => (Repr.reprPrec fn 0).pretty | .flow fn => (Repr.reprPrec fn 0).pretty
  | .lists fn => (Repr.reprPrec fn 0).pretty

/-- Straight functions first; what is outside of them may be an integer function with a flow, or one with lists. -/
def readSource (ir : Json) : Read (String × Source) := do
  let h ← readHead ir
  match readFn h with
  | .ok fn => return (h.name, .line fn)
  | .error why => match readFlow h with
    | .ok fn => return (h.name, .flow fn)
    | .error other => match readProg h with
      | .ok fn => return (h.name, .lists fn)
      | .error last => throw s!"{why} / {other} / {last}"

/-- States and proves `∀ xs, f xs = meaning of fn at xs`; gives the statement and the axioms used. -/
def proveSame (f : Name) (source : Source) (mode : Mode) (val : Name) : MetaM (String × Array Name) := do
  let (fnE, params) := match source with
    | .line fn => (toExpr fn, fn.params) | .flow fn => (toExpr fn, List.replicate fn.arity .int)
    | .lists fn => (toExpr fn, fn.params)
  let ints := mkApp (mkConst ``List [.zero]) (mkConst ``Int)
  let list (t : Lean.Expr) := mkApp (mkConst ``List [.zero]) t
  let ref (t : Lean.Expr) := mkApp (mkConst ``Ref) t
  let argTy := if mode == .heap then ``Arg else ``Plain
  let decls := params.toArray.mapIdx fun i t =>
    let ty := match mode, t with
      | _, .int => mkConst ``Int
      | .heap, .ints => ref ints | .heap, .rows => ref (list (ref ints))
      | .value, .ints => ints | .value, .rows => list ints
    (Name.mkSimple s!"x{i}", fun (_ : Array Lean.Expr) => pure ty)
  let ctor (t : Ty) : Name := argTy ++ (match t with | .int => `int | .ints => `ints | .rows => `rows)
  withLocalDeclsD decls fun xs => do
    let env ← if let .flow _ := source then mkListLit (mkConst ``Int) xs.toList else
      mkListLit (mkConst argTy) ((params.zip xs.toList).map fun (t, x) => mkApp (mkConst (ctor t)) x)
    let call := mkAppN (mkConst f) xs
    let left ← match source, mode with
      | .lists _, .value => mkAppM ``Lists.Prog.value #[fnE, env]
      | _, _ => pure call
    let right ← if let .lists fn := source then
        if mode == .value then mkAppOptM ``Except.ok #[mkConst ``PyException, none, call]
        else mkAppOptM (if fn.unit then ``Lists.Prog.act else ``Lists.Prog.run) #[mkConst val, none, fnE, env]
      else if mode == .heap then
        let rows ← if params.contains .rows then pure none
          else some <$> mkAppOptM ``rowsAsInts #[mkConst val, none]
        mkAppOptM ``Fn.run #[mkConst val, none, rows, fnE, env]
      else if let .flow _ := source then mkAppM ``Flow.value #[fnE, env]
      else mkAppM ``Fn.value #[fnE, env]
    Meta.check left
    Meta.check right
    let goalTy ← mkEq left right
    let goal ← mkFreshExprMVar goalTy
    let g ← goal.mvarId!.deltaTarget (· == f)
    let rest ← (Term.withSynthesize (Lean.Elab.Tactic.run g do
      match source with
      | .flow fn =>
        Lean.Elab.Tactic.evalTactic (← `(tactic| try flow_simp))
        closeFlow fn 32
      | .lists fn =>
        if mode == .value then
          Lean.Elab.Tactic.evalTactic (← `(tactic| try list_simp))
          Term.withoutErrToSorry <| Lean.Elab.Tactic.withoutRecover <| Lists.closeValue fn 64
        else
          Lean.Elab.Tactic.evalTactic (← `(tactic| try heap_simp))
          Term.withoutErrToSorry <| Lean.Elab.Tactic.withoutRecover <| Lists.closeHeap 64
      | .line _ => Lean.Elab.Tactic.evalTactic (← `(tactic| strict_same)))).run'
    noError
    unless rest.isEmpty do throwError "open goals {rest}"
    let statement ← mkForallFVars xs goalTy
    let proof ← instantiateMVars (← mkLambdaFVars xs (← instantiateMVars goal))
    let thm := f ++ `strict_same
    addDecl (.thmDecl { name := thm, levelParams := [], type := statement, value := proof })
    let axioms ← collectAxioms thm
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "axiom {a}"
    return ((← ppExpr statement).pretty, axioms)

def certify (task : Json) (code : String) (elaborate : String → IO (Environment × Option String)) : IO Json := do
  let no (stage : String) (why : String) : Json :=
    .mkObj [("result", .bool true), ("accepted", .bool false), ("stage", stage), ("why", why)]
  match readSource (task.getObjValD "ast") with
  | .error why => return no "function" why
  | .ok (name, fn) =>
  match readCertificate (task.getObjValD "certificate") with
  | .error why => return no "certificate" why
  | .ok c =>
  if text (task.getObjValD "certificate") "body" != fn.text then return no "certificate" "body"
  if let some why := fn.refusal c then return no "certificate" why
  let (env, failed) ← elaborate code
  if let some why := failed then return no "emitted" why
  let root := `PastaLean.User.Root
  let f := root ++ Name.mkSimple name
  let core : Core.Context := { fileName := "<certify>", fileMap := default }
  try
    let ((statement, axioms), _) ← ((proveSame f fn c.mode (root ++ `Val)).run' {} {}).toIO core { env }
    return .mkObj [("result", .bool true), ("accepted", .bool true), ("function", fn.repr),
      ("theorem", statement), ("axioms", .arr (axioms.map fun a => .str a.toString))]
  catch e => return no "emitted" s!"not the function of the source: {e}"

end PastaLean.Strict
