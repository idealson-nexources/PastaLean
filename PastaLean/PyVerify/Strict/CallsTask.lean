import PastaLean.PyVerify.Strict.Task
import PastaLean.PyVerify.Strict.Calls

/-!
# Strict translation — the task `certify` for functions of one file that call each other

Reads every function of the module from the IR, in the order of the certificate: a call of a function that has not been
read yet is refused, so there is no recursion. Then the certificate must say what was read: the body of each function, the
places written, the facts that the caller of the entry must establish, and one obligation for each parameter of each
inner call (`inner_arguments`: what the check `typed` gives). Last, the kernel accepts one theorem for each function on the emitted
text; the one of the entry has its callees in it, down to the last write and exception.
-/
set_option autoImplicit false

namespace PastaLean.Strict.Calls
open Lean Meta Elab

deriving instance Lean.ToExpr for Term
deriving instance Lean.ToExpr for Res
deriving instance Lean.ToExpr for Step
deriving instance Lean.ToExpr for Exit
deriving instance Lean.ToExpr for Fn

/-! ## Reading the IR -/

/-- A function that has been read. -/
structure Named where
  name : String
  params : Array String
  fn : Fn
  deriving Inhabited

structure Reader where
  function : String
  names : Array (String × Ty)
  before : Array Named
  /-- Every function of the module: none of these names may be bound. -/
  module : Array String
  obligations : Array Json := #[]
  writes : Array String := #[]

abbrev R := StateT Reader Read

def conclusion : Ty → String
  | .int => "exact-int" | .ints => "live-int-list" | .rows => "live-list-of-int-lists" | .bool => "exact-bool"
  | .flags => "live-list-of-bools"

/-- Line and column of a node, from 1 and from 0 as in Python's `ast`. -/
def position (j : Json) : R (Nat × Nat) := do
  match (j.getObjValAs? Nat "_line").toOption, (j.getObjValAs? Nat "_col").toOption with
  | some l, some (c + 1) => return (l, c)
  | _, _ => throw "a node without position"

def find (j : Json) : R (Nat × Ty) := do
  unless kind j == "Name" do throw s!"a name where {kind j} is"
  let names := (← get).names
  match names.findIdx? (·.1 == text j "id") with
  | some x => return (x, names[x]!.2)
  | none => throw s!"unbound name {text j "id"}"

def slotAs (j : Json) (t : Ty) : R Nat := do
  let (x, u) ← find j
  unless t == u do throw s!"{text j "id"} has another type"
  return x

def callee (j : Json) : R (Nat × Named) := do
  let f := field j "func"
  unless kind f == "Name" && isEmpty (field j "keywords") do throw "call"
  let s ← get
  match s.before.findIdx? (·.name == text f "id") with
  | some n => return (n, s.before[n]!)
  | none => throw s!"call of {text f "id"}, which is no function read before"

/-- What an expression gives, by its form. -/
def kindOf (j : Json) : R Ty := do
  match kind j with
  | "Name" => return (← find j).2
  | "List" => return .ints
  | "Subscript" =>
    if kind (field j "value") == "Name" then if (← find (field j "value")).2 == .rows then return .ints
    return .int
  | "Call" =>
    if text (field j "func") "id" == "len" then return .int
    match (← callee j).2.fn.exit.res with
    | .int => return .int | .ref => return .ints | .none => throw "a call without result used as a value"
  | _ => return .int

mutual
partial def readInt (j : Json) : R Term := do
  match kind j with
  | "Constant" => return .lit (← readNat j)
  | "Name" => return .var (← slotAs j .int)
  | "UnaryOp" =>
    unless text j "op" == "neg" do throw s!"operator {text j "op"}"
    return .neg (← readInt (field j "operand"))
  | "BinOp" =>
    let o ← match text j "op" with
      | "add" => pure Op.add | "sub" => pure Op.sub | "mul" => pure Op.mul | o => throw s!"operator {o}"
    return .bin o (← readInt (field j "left")) (← readInt (field j "right"))
  | "Subscript" => return .item (← readRefTerm (field j "value")) (← readInt (field j "slice"))
  | "Call" =>
    if text (field j "func") "id" == "len" then
      unless kind (field j "func") == "Name" do throw "call"
      let a ← plainCall j
      if kind a == "Name" then
        if let (x, .rows) ← find a then return .rowCount x
      return .len (← readRefTerm a)
    readCall .int j
  | k => throw s!"expression {k}"

partial def readRefTerm (j : Json) : R Term := do
  match kind j with
  | "Name" => return .var (← slotAs j .ints)
  | "Subscript" => return .row (← slotAs (field j "value") .rows) (← readInt (field j "slice"))
  | "List" =>
    let as ← (items j "elts").toList.mapM readInt
    return .new (as.foldr Term.int .nil)
  | "Call" => readCall .ref j
  | k => throw s!"{k} where a list is expected"

partial def readCall (res : Res) (j : Json) : R Term := do
  let (n, g) ← callee j
  unless g.fn.exit.res == res do throw s!"the result of {g.name}"
  return .call n (← readArgs j g)

/-- The arguments, one for each parameter, each with its obligation. -/
partial def readArgs (j : Json) (g : Named) : R Term := do
  let args := items j "args"
  unless args.size == g.params.size do throw s!"number of arguments of {g.name}"
  let (line, col) ← position j
  for i in [0:args.size] do
    let (l, c) ← position args[i]!
    modify fun s => { s with obligations := s.obligations.push <| .arr #[
      s!"{s.function}@{line}:{col}/{i}", g.name, g.params[i]!, conclusion (g.fn.params[i]!), l, c] }
  let terms ← (args.toList.zip g.fn.params).mapM fun (a, t) => do
    let u ← kindOf a
    unless t == u do throw s!"argument-type-unjustified: {conclusion t} at {(← position a).1}:{(← position a).2}"
    match t with
    | .int => let v ← readInt a; return (Term.int v ·)
    | .ints => let v ← readRefTerm a; return (Term.ref v ·)
    | .rows => let x ← slotAs a .rows; return (Term.rows x ·)
    | .bool | .flags => throw "a truth value as an argument"
  return terms.foldr (· ·) .nil
end

def bindName (j : Json) (t : Ty) : R Nat := do
  unless kind j == "Name" do throw "target"
  let n := text j "id"
  let s ← get
  if s.module.contains n || fixedNames.contains n then throw s!"name-capture: {n}"
  if s.names.any (·.1 == n) then slotAs j t
  else modifyGet fun s => (s.names.size, { s with names := s.names.push (n, t) })

def Term.text : Term → String
  | .lit n => toString n | .var x => s!"v{x}" | .neg a => s!"(-{a.text})"
  | .bin o a b => s!"({a.text} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text})"
  | .len a => s!"len({a.text})" | .rowCount x => s!"len(v{x})"
  | .item a k => s!"{a.text}[{k.text}]" | .row x k => s!"v{x}[{k.text}]"
  | .new a => s!"[{a.text}]" | .call f a => s!"f{f}({a.text})"
  | .nil => "" | .int a rest | .ref a rest => s!"{a.text}, {rest.text}" | .rows x rest => s!"v{x}, {rest.text}"

partial def readSteps : List Json → R (List Step × Option Exit)
  | [] => return ([], none)
  | j :: rest => do
    let next (s : Step) : R (List Step × Option Exit) := do
      let (steps, exit) ← readSteps rest
      return (s :: steps, exit)
    match kind j with
    | "Pass" | "Comment" => readSteps rest
    | "Return" =>
      unless rest.isEmpty do throw "code after return"
      let v := field j "value"
      match ← kindOf v with
      | .int => return ([], some (.int (← readInt v)))
      | .ints => return ([], some (.ref (← readRefTerm v)))
      | .rows | .bool | .flags => throw "a list of lists is returned"
    | "Raise" =>
      unless rest.isEmpty do throw "code after raise"
      match readExit ⟨#[], #[]⟩ j with
      | .ok (.raise m) => return ([], some (.raise m))
      | .error e => throw e
      | _ => throw "raise"
    | "Assign" =>
      let v := field j "value"
      let ty := field j "_decl_ty"
      match ← kindOf v with
      | .int =>
        unless isEmpty ty || isInt ty do throw "type of a local"
        let a ← readInt v
        next (.set (← bindName (field j "target") .int) a)
      | .ints =>
        unless isEmpty ty || isInts ty do throw "type of a local"
        let a ← readRefTerm v
        next (.bind (← bindName (field j "target") .ints) a)
      | .rows | .bool | .flags => throw "a second name for a list of lists"
    | "AugAssign" =>
      let x ← slotAs (field j "target") .int
      let o ← match text j "op" with
        | "add" => pure Op.add | "sub" => pure Op.sub | "mul" => pure Op.mul | o => throw s!"operator {o}"
      next (.set x (.bin o (.var x) (← readInt (field j "value"))))
    | "Expr" =>
      let call := field j "value"
      let f := field call "func"
      if kind call == "Call" && kind f == "Attribute" then
        unless text f "attr" == "append" do throw s!"method {text f "attr"}"
        let a ← plainCall call
        let xs ← readRefTerm (field f "value")
        modify fun s => { s with writes := s.writes.push xs.text }
        return ← next (.push xs (← readInt a))
      unless kind call == "Call" do throw s!"statement {kind call}"
      let (n, g) ← callee call
      next (.run g.fn.exit.res n (← readArgs call g))
    | "For" =>
      unless isEmpty (field j "orelse") do throw "loop"
      let r := field j "iter"
      unless kind r == "Name" || kind r == "Subscript" do throw "loop"
      let src ← readRefTerm r
      let i ← bindName (field j "target") .int
      let mut body := []
      for t in items j "body" do
        let call := field t "value"
        let f := field call "func"
        unless kind t == "Comment" || kind t == "Pass" do
          unless kind t == "Expr" && kind call == "Call" && kind f == "Attribute" && text f "attr" == "append" do
            throw "a loop with something else than appends"
          let a ← plainCall call
          let xs ← readRefTerm (field f "value")
          modify fun s => { s with writes := s.writes.push xs.text }
          body := body ++ [(xs, ← readInt a)]
      next (.each i src body)
    | k => throw s!"statement {k}"

structure File where
  fns : Array Named
  bodies : Array Json
  obligations : Array Json

def Step.text : Step → String
  | .set x a | .bind x a => s!"v{x} = {a.text}; " | .push xs a => s!"{xs.text}.append({a.text}); "
  | .run _ f as => s!"f{f}({as.text}); "
  | .each i src body => s!"for v{i} in {src.text}: [" ++
    String.join (body.map fun (xs, a) => s!"{xs.text}.append({a.text}); ") ++ "]; "

def Fn.text (fn : Fn) : String := String.join (fn.body.map Step.text) ++ match fn.exit with
  | .int a | .ref a => s!"return {a.text}; " | .raise m => s!"raise ValueError {m}; " | .none => ""

/-- All the functions of the module, in the order `order`, which the certificate gives. -/
def readFile (ir : Json) (order : Array String) : Read File := do
  let body := (items ir "body").filter (kind · != "Comment")
  unless kind ir == "Module" && body.all (kind · == "FunctionDef") do throw "a module of functions only"
  let module := body.map (text · "name")
  unless module.toList.eraseDups.length == module.size do throw "a function defined twice"
  unless order.size == module.size && order.toList.eraseDups.length == order.size && order.all module.contains do throw "order"
  let mut file : File := ⟨#[], #[], #[]⟩
  for name in order do
    let some f := body.find? (text · "name" == name) | throw "order"
    let h ← readFunction f
    for n in h.names do if module.contains n then throw s!"name-capture: {n}"
    let types ← h.types
    let start : Reader := { function := name, names := h.names.zip types, before := file.fns, module }
    let ((body, exit), s) ← (readSteps h.body).run start
    let fn : Fn := ⟨types.toList, body, exit.getD .none⟩
    let result ← if isInt h.returns then pure Res.int else if isInts h.returns then pure Res.ref
      else if kind h.returns == "Constant" && isEmpty (field h.returns "value") then pure Res.none else throw "return type"
    unless fn.exit.res == result do throw s!"the result of {name}"
    file := ⟨file.fns.push ⟨name, h.names, fn⟩,
      file.bodies.push (.arr #[name, fn.text, .arr (s.writes.map .str)]), file.obligations ++ s.obligations⟩
  return file

/-! ## The certificate -/

def Term.any (p : Term → Bool) (a : Term) : Bool := p a || match a with
  | .neg a | .len a | .new a | .call _ a | .row _ a => a.any p
  | .bin _ a b | .item a b | .int a b | .ref a b => a.any p || b.any p
  | .rows _ a => a.any p
  | _ => false

def Step.any (p : Term → Bool) : Step → Bool
  | .set _ a | .bind _ a | .run _ _ a => a.any p
  | .push a b => a.any p || b.any p
  | .each _ a body => a.any p || body.any fun (a, b) => a.any p || b.any p

def Fn.any (p : Term → Bool) (fn : Fn) : Bool :=
  fn.body.any (·.any p) || match fn.exit with | .int a | .ref a => a.any p | _ => false

/-- What the caller of the entry must establish. `functions-kept`: when a function of the file looks up another one, its
name still has the function that the file defines. `calls-succeed`: there is room for the frames. -/
def File.facts (file : File) (entry : Named) : List Json :=
  let one (k : String) (c : Bool) : List Json := if c then [.arr #[k]] else []
  let has (p : Fn → Bool) := file.fns.any (p ·.fn)
  let calls := has fun fn => fn.any (· matches .call ..) || fn.body.any (· matches .run ..)
  entry.fn.params.mapIdx (fun i t => .arr #[conclusion t, i])
    ++ one "builtin-len" (has (·.any (· matches .len _ | .rowCount _)))
    ++ one "builtin-ValueError" (has (·.exit matches .raise _))
    ++ one "append-succeeds" (has fun fn => fn.body.any fun s => s matches .push .. || s matches .each ..)
    ++ one "allocation-unobserved" (has (·.any (· matches .new _)))
    ++ one "functions-kept" calls ++ one "calls-succeed" calls

/-- The functions as `table` has them. -/
def File.fold (file : File) (n : Nat) : List Fn := ((file.fns.extract 0 n).toList.map (·.fn)).reverse

def File.refusal (file : File) (c : Json) : Option String :=
  match file.fns.find? (·.name == text c "entry") with
  | none => some "entry"
  | some entry =>
    if field c "mode" != "heap" then some "observable-state-requires-heap"
    else if field c "functions" != .arr file.bodies then some "body"
    else if field c "facts" != .arr (file.facts entry).toArray then some "facts"
    else if field c "obligations" != .arr file.obligations then some "obligations"
    else if !typed (file.fold file.fns.size) then some "ill-typed"
    else none

/-! ## The theorems on the emitted definitions -/

def resField : Res → Name | .int => ``Meaning.int | .ref => ``Meaning.ref | .none => ``Meaning.unit

private def refOf (t : Lean.Expr) : Lean.Expr := mkApp (mkConst ``Ref) t
private def listOf (t : Lean.Expr) : Lean.Expr := mkApp (mkConst ``List [.zero]) t
private def leanTy : Ty → Lean.Expr
  | .bool => mkConst ``Bool | .int => mkConst ``Int | .ints => refOf (listOf (mkConst ``Int)) | .rows => refOf (listOf (refOf (listOf (mkConst ``Int))))
  | .flags => refOf (listOf (mkConst ``Bool))
private def argOf : Ty → Name | .int => ``Arg.int | .ints => ``Arg.ints | .rows => ``Arg.rows | .bool => ``Arg.flag | .flags => ``Arg.flags

private def withArgs {α : Type} [Inhabited α] (fn : Fn) (k : Array Lean.Expr → Lean.Expr → MetaM α) : MetaM α :=
  withLocalDeclsD (fn.params.toArray.mapIdx fun i t => (Name.mkSimple s!"x{i}", fun _ => pure (leanTy t))) fun xs => do
    k xs (← mkListLit (mkConst ``Arg) ((fn.params.zip xs.toList).map fun (t, x) => mkApp (mkConst (argOf t)) x))

/-- For each function `f` of the file, in order, `∀ x₀ …, f x₀ … = (table fns n).int [x₀, …]` (`pure (f x₀ …)` when `f` is
emitted as a value). The proof of one takes the
functions that it calls as unknown ones, of which it has the theorems. -/
def prove (file : File) (entry : String) (root : Name) : MetaM (Array (String × Name) × List Json × Json) := do
  -- A file that touches no list has no cells of its own.
  let own := (← getEnv).contains (root ++ `Val)
  let val := if own then root ++ `Val else ``Blank
  let ints ← synthInstance (← mkAppM ``Storable #[mkConst val, listOf (mkConst ``Int)])
  -- The emitted function as an action; one that touches no memory is emitted as a value.
  let called (f : Name) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
    let e := mkAppN (mkConst f) xs
    let t ← whnfR (← inferType e)
    if t.isAppOfArity ``HeapM 2 then return e
    unless t.isConstOf ``Int || t.isConstOf ``Unit || t.isConstOf ``PUnit do throwError "{f} has the type {t}"
    mkAppOptM ``Pure.pure #[mkApp (mkConst ``HeapM) (mkConst val), none, none, e]
  let rows ← match ← trySynthInstance (← mkAppM ``Storable #[mkConst val, leanTy .rows |>.appArg!]) with
    | .some i => pure i
    | _ => mkAppOptM ``rowsAsInts #[mkConst val, ints]
  let tableOf (n : Nat) := mkAppN (mkConst ``table) #[mkConst val, ints, rows, toExpr (file.fold n)]
  let whole := tableOf file.fns.size
  let apply (m : Lean.Expr) (res : Res) (args : Lean.Expr) := mkAppM (resField res) #[m, args]
  let mut done : Array (String × Name) := #[]
  for h : n in [0:file.fns.size] do
    let g := file.fns[n]
    let f := root ++ Name.mkSimple g.name
    let res := g.fn.exit.res
    -- With `T` for the functions before, and what is known of them.
    let tableTy := mkApp (mkConst ``Table) (mkConst val)
    let known (T : Lean.Expr) (i : Nat) : MetaM Lean.Expr := do
      let c := file.fns[i]!
      withArgs c.fn fun ys args => do
        mkForallFVars ys (← mkEq (← apply (mkApp T (mkNatLit i)) c.fn.exit.res args)
          (← called (root ++ Name.mkSimple c.name) ys))
    let same ← withLocalDeclD `T tableTy fun T => do
      withLocalDeclsD ((Array.range n).map fun i => (Name.mkSimple s!"h{i}", fun _ => known T i)) fun hs => do
        withArgs g.fn fun xs args => do
          let right ← apply (mkAppN (mkConst ``Fn.meaning) #[mkConst val, ints, rows, T, toExpr g.fn]) res args
          let goalTy ← mkEq (← called f xs) right
          Meta.check goalTy
          let goal ← mkFreshExprMVar goalTy
          let m ← goal.mvarId!.deltaTarget (· == f)
          let simplify : Lean.Elab.Tactic.TacticM Unit := do
            Lean.Elab.Tactic.evalTactic (← `(tactic| try calls_simp))
          let rest ← (Term.withSynthesize (Lean.Elab.Tactic.run m do
            simplify
            Term.withoutErrToSorry <| Lean.Elab.Tactic.withoutRecover <| Lists.closeHeap simplify 128)).run'
          noError
          unless rest.isEmpty do throwError "open goals {rest}"
          mkLambdaFVars (#[T] ++ hs ++ xs) (← instantiateMVars goal)
    let facts ← done.mapIdxM fun i (_, thm) => withArgs file.fns[i]!.fn fun ys _ => do
      mkLambdaFVars ys (← mkEqSymm (mkAppN (mkConst thm) ys))
    let (statement, proof) ← withArgs g.fn fun xs args => do
      let right ← apply (mkApp whole (mkNatLit n)) res args
      return (← mkForallFVars xs (← mkEq (← called f xs) right),
        ← mkLambdaFVars xs (mkAppN same (#[tableOf n] ++ facts ++ xs)).headBeta)
    let thm := f ++ `strict_same
    addDecl (.thmDecl { name := thm, levelParams := [], type := statement, value := ← instantiateMVars proof })
    for a in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "axiom {a}"
    done := done.push (g.name, thm)
  let mut apart := []
  if file.fns.any (·.fn.params.contains .rows) then
    apart := apart ++ [← cellsApart (root ++ `file) (mkAppN (mkConst ``Apart) #[mkConst val, ints, rows])]
  let params := ((file.fns.find? (·.name == entry)).map (·.fn.params)).getD []
  let plain := (file.fns.find? (·.name == entry)).any (·.fn.plain)
  let heap := mkAppN (mkConst ``sampleHeap) #[mkConst val, ints, rows]
  let fit := mkAppN (mkConst ``Fit) #[mkConst val, ints, rows, heap]
  let holds ← mkAppM ``List.Forall₂ #[fit, ← mkAppM ``List.map #[mkConst ``sampleArg, toExpr params], toExpr params]
  return (done, apart, ← hypotheses (root ++ `file) (mkAppN (mkConst ``premises_hold) #[mkConst val, ints, rows, toExpr params]) holds apart
    "a list [5] at 0, a list at 1 that has it as its only item; each parameter gets the one of its type, each int 3" plain)

def asks (task : Json) : Bool := text (field task "certificate") "rule" == "calls"

def certify (task : Json) (code : String) (elaborate : String → IO (Environment × Option String)) : IO Json := do
  let no (stage : String) (why : String) : Json :=
    .mkObj [("result", .bool true), ("accepted", .bool false), ("stage", stage), ("why", why)]
  let c := field task "certificate"
  match readFile (field task "ast") ((items c "functions").map fun | .arr #[.str n, _, _] => n | _ => "") with
  | .error why => return no "function" why
  | .ok file =>
  if let some why := file.refusal c then return no "certificate" why
  let (env, failed) ← elaborate code
  if let some why := failed then return no "emitted" why
  let root := `PastaLean.User.Root
  let core : Core.Context := { fileName := "<certify>", fileMap := default, maxHeartbeats := 400000000 }
  try
    let (answer, _) ← ((do
      let (done, apart, known) ← prove file (text c "entry") root
      let some (_, thm) := done.find? (·.1 == text c "entry") | throwError "entry"
      return ((← ppExpr (← getConstInfo thm).type).pretty, ← collectAxioms thm, apart, known) : MetaM _).run' {} {}).toIO core { env }
    return .mkObj [("result", .bool true), ("accepted", .bool true),
      ("function", (Repr.reprPrec (file.fold file.fns.size) 0).pretty), ("theorem", answer.1),
      ("axioms", .arr (answer.2.1.map fun a => .str a.toString)),
      ("premises", .arr (answer.2.2.1 ++ differentLists c).toArray), ("hypotheses", answer.2.2.2)]
  catch e => return no "emitted" s!"not the functions of the source: {e}"

end PastaLean.Strict.Calls
