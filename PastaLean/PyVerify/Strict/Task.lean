import Lean
import PastaLean.PyVerify.Strict.Rules

/-!
# Strict translation — the task `certify`

Takes the IR of a module, a certificate and the emitted Lean. Accepts only if
1. the IR is one function of the fragment, read here and not by the caller;
2. the certificate passes `check`;
3. the emitted text elaborates, and the kernel accepts, for its own definition `f`,
   `∀ x₀ …, f x₀ … = Fn.run fn [x₀, …]` (heap) or `Fn.value fn [x₀, …]` (value).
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

/-! ## The function in the IR -/

abbrev Read := Except String

private def kind (j : Json) : String := (j.getObjValAs? String "node_type").toOption.getD ""
private def field (j : Json) (k : String) : Json := j.getObjValD k
private def text (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
private def items (j : Json) (k : String) : Array Json := (j.getObjValAs? (Array Json) k).toOption.getD #[]
private def isEmpty : Json → Bool
  | .null => true | .arr a => a.isEmpty | .obj o => o.toList.isEmpty | _ => false

/-- Names whose meaning the fragment fixes. A function or a parameter with such a name captures it. -/
def fixedNames : List String := ["len", "int", "list", "ValueError"]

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

/-- The function that the module consists of, and its name. -/
def readFn (ir : Json) : Read (String × Fn) := do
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
  let types ← args.mapM fun j => readTy (field j "annotation")
  let s : Scope := ⟨names, types⟩
  let body := (items f "body").toList
  let last :: init := body.reverse | throw "empty body"
  let ends := kind last != "Expr"
  let exit ← if ends then readExit s last else pure .none
  let body ← (if ends then init.reverse else body).mapM (readAppend s)
  let result := field f "returns"
  let expected := match exit with
    | .ret _ => kind result == "Name" && text result "id" == "int"
    | _ => kind result == "Constant" && isEmpty (field result "value")
  unless expected do throw "return type"
  return (name, ⟨types.toList, body, exit⟩)

/-! ## The certificate, as JSON -/

def Place.toJson : Place → Json | .param x => .arr #[x] | .edge x k => .arr #[x, k]
def Fact.toJson : Fact → Json
  | .exactInt x => .arr #["exact-int", x] | .intList x => .arr #["live-int-list", x]
  | .rowList x => .arr #["live-list-of-int-lists", x] | .edges x n => .arr #["at-least-edges", x, n]
  | .builtinLen => .arr #["builtin-len"] | .builtinValueError => .arr #["builtin-ValueError"]
  | .appendSucceeds => .arr #["append-succeeds"]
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
    | "builtin-ValueError", none, _ => pure .builtinValueError
    | "append-succeeds", none, _ => pure .appendSucceeds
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

/-! ## The theorem on the emitted definition -/

/-- States and proves `∀ xs, f xs = meaning of fn at xs`; gives the statement and the axioms used. -/
def proveSame (f : Name) (fn : Fn) (mode : Mode) (val : Name) : MetaM (String × Array Name) := do
  let fnE := toExpr fn
  let ints := mkApp (mkConst ``List [.zero]) (mkConst ``Int)
  let list (t : Lean.Expr) := mkApp (mkConst ``List [.zero]) t
  let ref (t : Lean.Expr) := mkApp (mkConst ``Ref) t
  let argTy := if mode == .heap then ``Arg else ``Plain
  let decls := fn.params.toArray.mapIdx fun i t =>
    let ty := match mode, t with
      | _, .int => mkConst ``Int
      | .heap, .ints => ref ints | .heap, .rows => ref (list (ref ints))
      | .value, .ints => ints | .value, .rows => list ints
    (Name.mkSimple s!"x{i}", fun (_ : Array Lean.Expr) => pure ty)
  let ctor (t : Ty) : Name := argTy ++ (match t with | .int => `int | .ints => `ints | .rows => `rows)
  withLocalDeclsD decls fun xs => do
    let env ← mkListLit (mkConst argTy) ((fn.params.zip xs.toList).map fun (t, x) => mkApp (mkConst (ctor t)) x)
    let left := mkAppN (mkConst f) xs
    let right ← if mode == .heap then
        let rows ← if fn.params.contains .rows then pure none
          else some <$> mkAppOptM ``rowsAsInts #[mkConst val, none]
        mkAppOptM ``Fn.run #[mkConst val, none, rows, fnE, env]
      else mkAppM ``Fn.value #[fnE, env]
    Meta.check left
    let goalTy ← mkEq left right
    let goal ← mkFreshExprMVar goalTy
    let g ← goal.mvarId!.deltaTarget (· == f)
    let rest ← (Term.withSynthesize (Lean.Elab.Tactic.run g do
      Lean.Elab.Tactic.evalTactic (← `(tactic| strict_same)))).run'
    unless rest.isEmpty do throwError "open goals"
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
  match readFn (task.getObjValD "ast") with
  | .error why => return no "function" why
  | .ok (name, fn) =>
  match readCertificate (task.getObjValD "certificate") with
  | .error why => return no "certificate" why
  | .ok c =>
  if text (task.getObjValD "certificate") "body" != fn.text then return no "certificate" "body"
  if let some why := refusal fn c then return no "certificate" why
  let (env, failed) ← elaborate code
  if let some why := failed then return no "emitted" why
  let root := `PastaLean.User.Root
  let f := root ++ Name.mkSimple name
  let core : Core.Context := { fileName := "<certify>", fileMap := default }
  try
    let ((statement, axioms), _) ← ((proveSame f fn c.mode (root ++ `Val)).run' {} {}).toIO core { env }
    return .mkObj [("result", .bool true), ("accepted", .bool true), ("function", (repr fn).pretty),
      ("theorem", statement), ("axioms", .arr (axioms.map fun a => .str a.toString))]
  catch e => return no "emitted" s!"not the function of the source: {e}"

end PastaLean.Strict
