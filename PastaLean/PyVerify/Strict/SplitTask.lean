import PastaLean.PyVerify.Strict.Task
import PastaLean.PyVerify.Strict.Split

/-!
# Strict translation — the task `certify` for a split function

Takes the IR of a module, a certificate and the emitted Lean. The function is read here, its regions, its
run-time checks and its cost are computed here, and the certificate must say the same. Then the kernel must accept,
for the emitted definition `f` itself,
`∀ h : Host, h.Faithful p → ∀ v₀ …, f h.runtime v₀ … = h.whole [v₀, …]`, by way of
1. for each pure function `g`: `Lists.Prog.value g [x₀, …] = .ok (g x₀ …)`, and `g_array xs … = g xs.toList …`;
   for each one that writes: `g x₀ … = Lists.Prog.run g [x₀, …]` on a heap, and what the region gives is what that run
   returns and appends;
2. `∀ rt v₀ …, f rt v₀ … = Prog.split rt p codes [v₀, …]`, in any lawful monad;
3. `split_sound`.
-/
set_option autoImplicit false

namespace PastaLean.Strict.Splits
open Lean Meta Elab PastaLean.Split

deriving instance Lean.ToExpr for PastaLean.Split.Op
deriving instance Lean.ToExpr for PastaLean.Split.Rel
deriving instance Lean.ToExpr for Calc
deriving instance Lean.ToExpr for Kind
deriving instance Lean.ToExpr for Atom
deriving instance Lean.ToExpr for Exp, Args
deriving instance Lean.ToExpr for Splits.Test
deriving instance Lean.ToExpr for Splits.Block
deriving instance Lean.ToExpr for Callee
deriving instance Lean.ToExpr for Splits.Prog

/-! ## The function in the IR -/

partial def mentions (n : String) : Json → Bool
  | .str s => s == n || s == "*"
  | .arr a => a.any (mentions n)
  | .obj o => o.toList.any fun (_, v) => mentions n v
  | _ => false

/-- Does a statement give `n` a value, or import everything? -/
partial def binds (n : String) : Json → Bool
  | .arr a => a.any (binds n)
  | .obj o => o.toList.any fun (k, v) =>
    if ["target", "targets", "optional_vars", "names", "name", "asname"].contains k then mentions n v else binds n v
  | _ => false

/-- The only definition of `name`, at the top of the module, whose name nothing else there binds. -/
def findFunction (ir : Json) (name : String) : Read Json := do
  let here := (items ir "body").filter fun j => ["FunctionDef", "AsyncFunctionDef", "ClassDef"].contains (kind j)
  let #[f] := here.filter (text · "name" == name) | throw s!"{name} is not one function of the module"
  unless kind f == "FunctionDef" do throw s!"{name} is not a function"
  for j in items ir "body" do
    unless here.contains j || kind j == "DocString" do
      if binds name j then throw s!"{name} is bound by the module outside of its definition"
  return f

structure State where
  names : Array String
  callees : Array Callee := #[]
  /-- The names called that are left to the interpreter. -/
  frees : Array String := #[]
  /-- How many regions are expressions. -/
  expressions : Nat := 0

abbrev Reading := StateT State Read

def readCallee (ir : Json) (name : String) : Read Callee := do
  let h ← readFunction (← findFunction ir name)
  let fn ← readProg h
  let kinds ← fn.params.mapM fun | .int => pure Kind.int | .ints => pure Kind.ints | .rows | .bool | .flags => throw "type"
  let c : Callee := ⟨name, (if fn.body.terms.any (·.lens) then ["len"] else []) ++
    (if fn.body.loops true then ["range"] else []), kinds, fn⟩
  unless c.pure || c.writer do
    if !fn.body.pushes.isEmpty then
      throw s!"{name} writes, and is not straight code on one list that returns an integer"
    throw s!"{name} is not a pure region: {(fn.refusal ⟨.value, fn.needs, fn.reads, fn.writes⟩).getD "it makes a list"}"
  return c

def readAtom (j : Json) : Reading Atom := do
  match kind j with
  | "Constant" => return .lit (← readNat j)
  | "UnaryOp" =>
    unless text j "op" == "neg" do throw s!"operator {text j "op"}"
    return .lit (-(← readNat (field j "operand")))
  | "Name" => match (← get).names.idxOf? (text j "id") with
    | some x => return .var x
    | none => throw s!"unbound name {text j "id"}"
  | k => throw s!"{k} where a name or a constant is expected"

def intOp? (j : Json) : Option PastaLean.Split.Op :=
  if kind j != "BinOp" then none else
  match text j "op" with | "add" => some .add | "sub" => some .sub | "mul" => some .mul | _ => none

/-- How many operators the expression has at its top. -/
partial def operators (j : Json) : Nat :=
  if (intOp? j).isSome then operators (field j "left") + operators (field j "right") + 1 else 0

mutual
/-- An expression of several operators, and its parts after those of `parts`. -/
partial def readArith (ir : Json) (j : Json) (parts : Array Exp) : Reading (Calc × Array Exp) := do
  match intOp? j with
  | some o =>
    let (a, parts) ← readArith ir (field j "left") parts
    let (b, parts) ← readArith ir (field j "right") parts
    return (.bin o a b, parts)
  | none => match ← readExp ir j with
    | .atom (.lit n) => return (.lit n, parts)
    | e => return (.leaf parts.size, parts.push e)

partial def readExp (ir : Json) (j : Json) : Reading Exp := do
  match kind j with
  | "Constant" | "UnaryOp" | "Name" => return .atom (← readAtom j)
  | "Attribute" => return .attr (← readExp ir (field j "value")) (text j "attr")
  | "Subscript" =>
    match kind (field j "slice"), field (field j "slice") "value" with
    | "Constant", .str k => return .item (← readExp ir (field j "value")) k
    | _, _ => return .get (← readExp ir (field j "value")) (← readExp ir (field j "slice"))
  | "BinOp" =>
    if operators j > 1 then
      let (t, parts) ← readArith ir j #[]
      unless parts.isEmpty do
        modify fun s => { s with expressions := s.expressions + 1 }
        return .arith s!"expression {(← get).expressions}" t (parts.toList.foldr .cons .nil)
    let o ← match text j "op" with
      | "add" => pure PastaLean.Split.Op.add | "sub" => pure .sub | "mul" => pure .mul | o => throw s!"operator {o}"
    return .bin o (← readExp ir (field j "left")) (← readExp ir (field j "right"))
  | "Compare" =>
    unless text j "op" == "is" do throw s!"comparison {text j "op"} as a value"
    return .same (← readExp ir (field j "left")) (← readExp ir (field j "right"))
  | "Call" =>
    unless isEmpty (field j "keywords") do throw "call"
    if kind (field j "func") == "Attribute" then
      let e ← readExp ir (field (field j "func") "value")
      return .meth e (text (field j "func") "attr") ((← (items j "args").toList.mapM (readExp ir)).foldr .cons .nil)
    unless kind (field j "func") == "Name" do throw "call"
    let f := text (field j "func") "id"
    let s ← get
    if s.names.contains f then throw s!"call of the local {f}"
    if f == "len" then return .len (← readExp ir (← plainCall j))
    let k ← match s.callees.findIdx? (·.name == f), readCallee ir f with
      | some k, _ => pure k
      | none, .ok c => do
        modify fun s => { s with callees := s.callees.push c }
        pure s.callees.size
      | none, .error _ => do
        modify fun s => { s with frees := s.frees.push f }
        return .free f ((← (items j "args").toList.mapM (readExp ir)).foldr .cons .nil)
    let args ← (items j "args").toList.mapM (readExp ir)
    unless args.length == (← get).callees[k]!.kinds.length do throw "number of arguments"
    return .call k (args.foldr .cons .nil)
  | k => throw s!"expression {k}"
end

partial def readTest (ir : Json) (j : Json) : Reading Test := do
  unless kind j == "Compare" do throw s!"condition {kind j}"
  let a ← readExp ir (field j "left")
  let b ← readExp ir (field j "right")
  match text j "op" with
  | "is" => return .same a b
  | "isnot" => return .not (.same a b)
  | "lt" => return .rel .lt a b | "le" => return .rel .le a b | "gt" => return .rel .gt a b
  | "ge" => return .rel .ge a b | "eq" => return .rel .eq a b | "ne" => return .rel .ne a b
  | o => throw s!"comparison {o}"

partial def readBlock (ir : Json) (f : String) : List Json → Reading Block
  | [] => return .done
  | j :: rest => do
    match kind j with
    | "Pass" => readBlock ir f rest
    | "Return" =>
      unless rest.isEmpty do throw "code after return"
      let v := field j "value"
      if kind v == "Tuple" then
        let #[a, b] := items v "elts" | throw "tuple"
        return .pair (← readExp ir a) (← readExp ir b)
      return .ret (← readExp ir v)
    | "Assign" =>
      let e ← readExp ir (field j "value")
      let t := field j "target"
      unless kind t == "Name" do throw s!"assignment to {kind t}"
      let n := text t "id"
      let s ← get
      if n == f || fixedNames.contains n || s.callees.any (·.name == n) || s.frees.contains n then throw s!"name-capture: {n}"
      let x ← match s.names.idxOf? n with
        | some x => pure x
        | none => do set { s with names := s.names.push n }; pure s.names.size
      return .set x e (← readBlock ir f rest)
    | "Expr" =>
      let v := field j "value"
      if kind v == "Call" && kind (field v "func") == "Attribute" && text (field v "func") "attr" == "append" then
        let a ← plainCall v
        return .append (← readExp ir (field (field v "func") "value")) (← readAtom a) (← readBlock ir f rest)
      return .act (← readExp ir v) (← readBlock ir f rest)
    | "If" =>
      let c ← readTest ir (field j "test")
      let yes ← readBlock ir f (items j "body").toList
      let no ← readBlock ir f (items j "orelse").toList
      return .ite c yes no (← readBlock ir f rest)
    | k => throw s!"statement {k}"

def readSplit (ir : Json) (name : String) : Read Prog := do
  let h ← readFunction (← findFunction ir name)
  let (body, s) ← (readBlock ir name h.body).run { names := h.names }
  if s.callees.any (·.name == name) || s.frees.contains name then throw "recursion"
  return ⟨h.names.size, s.callees.toList, body⟩

/-! ## What the certificate says -/

def Atom.bound (k : List Nat) : Atom → Bool | .var x => k.contains x | .lit _ => true
mutual
def Exp.bound (k : List Nat) : Exp → Bool
  | .atom a => a.bound k | .call _ as | .free _ as | .arith _ _ as => as.bound k | .attr e _ | .item e _ | .len e => e.bound k
  | .meth e _ as => e.bound k && as.bound k
  | .bin _ a b | .same a b | .get a b => a.bound k && b.bound k
def Args.bound (k : List Nat) : Args → Bool | .nil => true | .cons a rest => a.bound k && rest.bound k
end
def Test.bound (k : List Nat) : Test → Bool
  | .rel _ a b | .same a b => a.bound k && b.bound k | .not t => t.bound k

/-- Every path binds the names that it reads; nothing follows a `return`. -/
def Block.ends : Block → List Nat → Lists.Ends
  | .done, k => .goes ⟨k, []⟩
  | .ret e, k => if e.bound k then .returned else .refused
  | .pair a b, k => if a.bound k && b.bound k then .returned else .refused
  | .set x e rest, k => if e.bound k then rest.ends (x :: k) else .refused
  | .act e rest, k => if e.bound k then rest.ends k else .refused
  | .append e a rest, k => if e.bound k && a.bound k then rest.ends k else .refused
  | .ite c yes no rest, k =>
    if !c.bound k then .refused else
    match (yes.ends k).join (no.ends k) with
    | .refused => .refused
    | .returned => if rest = .done then .returned else .refused
    | .goes k => rest.ends k.ints

def Atom.text : Atom → String | .var x => s!"v{x}" | .lit n => toString n
def relText : PastaLean.Split.Rel → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def _root_.PastaLean.Split.Calc.text (parts : List String) : Calc → String
  | .leaf i => parts[i]?.getD "?" | .lit n => toString n
  | .bin o a b => s!"({a.text parts} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text parts})"

mutual
def Exp.text (cs : List Callee) : Exp → String
  | .atom a => a.text
  | .call f as => s!"{(cs[f]?.map (·.name)).getD "?"}({", ".intercalate (as.texts cs)})"
  | .free f as => s!"{f}({", ".intercalate (as.texts cs)})"
  | .arith _ t as => Calc.text (as.texts cs) t
  | .attr e n => s!"{e.text cs}.{n}"
  | .item e k => s!"{e.text cs}[{(Json.str k).compress}]"
  | .len e => s!"len({e.text cs})"
  | .get e k => s!"{e.text cs}[{k.text cs}]"
  | .meth e n as => s!"{e.text cs}.{n}({", ".intercalate (as.texts cs)})"
  | .bin o a b => s!"({a.text cs} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text cs})"
  | .same a b => s!"({a.text cs} is {b.text cs})"
def Args.texts (cs : List Callee) : Args → List String | .nil => [] | .cons a rest => a.text cs :: rest.texts cs
end

def Test.text (cs : List Callee) : Test → String
  | .rel r a b => s!"{a.text cs} {relText r} {b.text cs}"
  | .same a b => s!"{a.text cs} is {b.text cs}" | .not t => s!"not {t.text cs}"

def Block.text (cs : List Callee) : Block → String
  | .done => ""
  | .ret e => s!"return {e.text cs}; " | .pair a b => s!"return {a.text cs}, {b.text cs}; "
  | .set x e rest => s!"v{x} = {e.text cs}; {rest.text cs}"
  | .act e rest => s!"{e.text cs}; {rest.text cs}"
  | .append e a rest => s!"{e.text cs}.append({a.text}); {rest.text cs}"
  | .ite c yes no rest => s!"if {c.text cs} [ {yes.text cs}] else [ {no.text cs}]; {rest.text cs}"

inductive Region | pure | writes | state | interpreted
  deriving DecidableEq

def Region.text : Region → String | .pure => "pure" | .writes => "writes" | .state => "state" | .interpreted => "interpreted"

mutual
/-- The operations with their region, in the order in which Python does them. -/
def Exp.ops (cs : List Callee) : Exp → List (Region × String)
  | .atom _ => []
  | .call f as => (.state, (cs[f]?.map (·.name)).getD "?") :: as.ops cs ++
    [(if cs[f]?.any (·.writer) then .writes else .pure, (Exp.call f as).text cs)]
  | .free f as => (.state, f) :: as.ops cs ++ [(.interpreted, (Exp.free f as).text cs)]
  | .arith n t as => as.ops cs ++ [(.pure, (Exp.arith n t as).text cs)]
  | .attr a n => a.ops cs ++ [(.interpreted, (Exp.attr a n).text cs)]
  | .item a k => a.ops cs ++ [(.state, (Exp.item a k).text cs)]
  | .len a => (.state, "len") :: a.ops cs ++ [(.state, (Exp.len a).text cs)]
  | .get a k => a.ops cs ++ k.ops cs ++ [(.interpreted, (Exp.get a k).text cs)]
  | .meth e n as => e.ops cs ++ [(.interpreted, (Exp.attr e n).text cs)] ++ as.ops cs ++
    [(.interpreted, (Exp.meth e n as).text cs)]
  | .bin o a b => a.ops cs ++ b.ops cs ++ [(.state, (Exp.bin o a b).text cs)]
  | .same a b => a.ops cs ++ b.ops cs ++ [(.state, (Exp.same a b).text cs)]
def Args.ops (cs : List Callee) : Args → List (Region × String)
  | .nil => [] | .cons a rest => a.ops cs ++ rest.ops cs
end

def Test.ops (cs : List Callee) : Test → List (Region × String)
  | .rel r a b => a.ops cs ++ b.ops cs ++ [(.state, Test.text cs (.rel r a b))]
  | .same a b => a.ops cs ++ b.ops cs ++ [(.state, Test.text cs (.same a b))]
  | .not t => t.ops cs

def Block.ops (cs : List Callee) : Block → List (Region × String)
  | .done => []
  | .ret e => e.ops cs | .pair a b => a.ops cs ++ b.ops cs
  | .set _ e rest | .act e rest => e.ops cs ++ rest.ops cs
  | .append e a rest => e.ops cs ++ [(.state, s!"{e.text cs}.append({a.text})")] ++ rest.ops cs
  | .ite c yes no rest =>
    c.ops cs ++ [(.state, "if")] ++ yes.ops cs ++ [(.state, "else")] ++ no.ops cs ++ [(.state, "end")] ++ rest.ops cs

def group : List (Region × String) → List (Region × List String)
  | [] => []
  | (r, t) :: rest => match group rest with
    | (q, ts) :: more => if r = q then (r, t :: ts) :: more else (r, [t]) :: (q, ts) :: more
    | [] => [(r, [t])]

mutual
/-- The regions, with the texts of what they are given: `none` for one that is an expression. -/
def Exp.calls (cs : List Callee) : Exp → List (Option Nat × List String)
  | .atom _ => [] | .call f as => as.calls cs ++ [(some f, as.texts cs)] | .free _ as => as.calls cs
  | .arith _ t as => as.calls cs ++ [(none, t.text (as.texts cs) :: as.texts cs)] | .attr e _ | .item e _ | .len e => e.calls cs
  | .meth e _ as => e.calls cs ++ as.calls cs
  | .bin _ a b | .same a b | .get a b => a.calls cs ++ b.calls cs
def Args.calls (cs : List Callee) : Args → List (Option Nat × List String)
  | .nil => [] | .cons a rest => a.calls cs ++ rest.calls cs
end
def Test.calls (cs : List Callee) : Test → List (Option Nat × List String)
  | .rel _ a b | .same a b => a.calls cs ++ b.calls cs | .not t => t.calls cs
def Block.calls (cs : List Callee) : Block → List (Option Nat × List String)
  | .done => [] | .ret e => e.calls cs | .pair a b => a.calls cs ++ b.calls cs
  | .set _ e rest | .act e rest | .append e _ rest => e.calls cs ++ rest.calls cs
  | .ite c yes no rest => c.calls cs ++ yes.calls cs ++ no.calls cs ++ rest.calls cs

private def strs (l : List String) : Json := .arr (l.map Json.str).toArray

/-- Looked at when the program runs: at the entry (`quiet`), then where each pure region begins. -/
def Prog.checks (p : Prog) : List Json :=
  strs ["quiet"] :: (p.body.calls p.callees).flatMap fun (f, as) => match f.bind (p.callees[·]?) with
    | none => as.tail.map fun a => strs ["exact-int", a]
    | some c => strs ["quiet"] :: strs ["kept", c.name] :: strs ("still" :: c.uses) ::
      (c.kinds.zip as).map fun (k, a) => strs [if k = .int then "exact-int" else "list-of-exact-ints", a]

/-- What the split costs, in what can be counted without a run: the lists read whole before a pure region, the pure
functions with a loop, and the operations given to the interpreter. -/
def Prog.cost (p : Prog) : Json := .mkObj [
  ("copies", strs ((p.body.calls p.callees).flatMap fun (f, as) => match f.bind (p.callees[·]?) with
    | none => [] | some c => (c.kinds.zip as).filterMap fun (k, a) => if k = .ints then some a else none)),
  ("loops", strs ((p.callees.filter (·.fn.body.loops false)).map (·.name))),
  ("handed", ((p.body.ops p.callees).filter (·.1 = .interpreted)).length)]

def Prog.certificate (p : Prog) (name : String) : List (String × Json) := [
  ("function", name),
  ("body", p.body.text p.callees),
  ("callees", .arr (p.callees.map fun c => .mkObj [("name", c.name), ("uses", strs c.uses),
    ("facts", .arr (c.fn.needs.map Fact.toJson).toArray), ("body", c.fn.body.text)]).toArray),
  ("regions", .arr ((group (p.body.ops p.callees)).map fun (r, ts) => .arr #[r.text, strs ts]).toArray),
  ("expressions", strs ((p.body.calls p.callees).filterMap fun (f, as) => if f.isNone then as.head? else none)),
  ("checks", .arr p.checks.toArray),
  ("assumes", strs ["faithful-interpreter", "runtime-laws"]),
  ("cost", p.cost)]

def Prog.refusal (p : Prog) (name : String) (j : Json) : Option String :=
  if p.body.ends (List.range p.arity) = .refused then some "unbound-name"
  else if !(p.callees.all fun c => c.pure || c.writer) then some "pure"
  else if (p.body.calls p.callees).isEmpty then some "no pure region"
  else ((p.certificate name).find? fun (k, v) => field j k != v).map (·.1)

/-! ## The theorems on the emitted definitions -/

private def onlyStandard (thm : Name) : MetaM (Array Name) := do
  let axioms ← collectAxioms thm
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "axiom {a}"
  return axioms

private def prove (thm : Name) (type proof : Syntax.Term) : TermElabM Unit := Term.withoutErrToSorry do
  let statement ← Term.elabTerm type none
  Term.synthesizeSyntheticMVarsNoPostponing
  let statement ← instantiateMVars statement
  let value ← Term.elabTermEnsuringType proof statement
  Term.synthesizeSyntheticMVarsNoPostponing
  noError
  let value ← instantiateMVars value
  if value.hasMVar || statement.hasMVar then throwError "open goals"
  addDecl (.thmDecl { name := thm, levelParams := [], type := statement, value })

def proveSplit (root : Name) (name : String) (p : Prog) : TermElabM (String × Array Name) := do
  let quoteNat (n : Nat) := Syntax.mkNumLit (toString n)
  let mut codes : Array Syntax.Term := #[]
  let mut rights : Array Syntax.Term := #[]
  for c in p.callees do
    let g := root ++ Name.mkSimple c.name
    if c.writer then
      discard <| Strict.proveSame g (.lists c.fn) .heap ``Own
      let r := mkIdent `r
      let gs := mkIdent `gs
      let args ← c.kinds.toArray.mapIdxM fun i k => match k with
        | .int => `(intAt $gs $(quoteNat i)) | .ints => `($r)
      let own := quoteNat (c.kinds.idxOf .ints)
      let code ← `(fun ($gs : List Given) => appended (fun $r => $(mkCIdent g) $args*) (intsAt $gs $own))
      codes := codes.push (← `(Code.writes $code))
      let xs := (List.range c.kinds.length).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
      let at_ := xs[c.kinds.idxOf .ints]!
      let ys := (xs.zip c.kinds.toArray).map fun (x, k) => if k = .ints then r else x
      let callee ← Term.exprToSyntax (toExpr c)
      prove (g ++ `right) (← `(Writes ($callee : Callee) $code))
        (← `(fun $xs* => ⟨$at_, rfl, congrArg (appended · $at_) (funext fun $r => $(mkCIdent (g ++ `strict_same)) $ys*)⟩))
      rights := rights.push (← `(⟨rfl, $(mkCIdent (g ++ `right))⟩))
      continue
    let array := root ++ Name.mkSimple (c.name ++ "_array")
    discard <| Strict.proveSame g (.lists c.fn) .value (root ++ `Val)
    let xs := (List.range c.kinds.length).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
    let binders ← (xs.zip c.kinds.toArray).mapM fun (x, k) => match k with
      | .int => `(bracketedBinder| ($x : Int)) | .ints => `(bracketedBinder| ($x : Array Int))
    let plain ← (xs.zip c.kinds.toArray).mapM fun (x, k) => match k with
      | .int => `($x) | .ints => `(($x).toList)
    let same := array ++ `same
    prove same (← `(∀ $binders*, $(mkCIdent array) $xs* = $(mkCIdent g) $plain*))
      (← `(by intros; simp only [$(mkCIdent array):ident, $(mkCIdent g):ident, pyLen_toList,
        pyGetItem_toList, pyIter_toList]))
    let gs := mkIdent `gs
    let args ← c.kinds.toArray.mapIdxM fun i k => match k with
      | .int => `(intAt $gs $(quoteNat i)) | .ints => `(intsAt $gs $(quoteNat i))
    let code ← `(fun ($gs : List Given) => $(mkCIdent array) $args*)
    codes := codes.push (← `(Code.pure $code))
    let callee ← Term.exprToSyntax (toExpr c)
    prove (array ++ `right) (← `(Right ($callee : Callee).fn $code))
      (← `(right_of ($callee : Callee).kinds rfl (fun $xs* => (($(mkCIdent (g ++ `strict_same))) $plain*).trans
        (congrArg Except.ok ($(mkCIdent same) $xs*).symm))))
    rights := rights.push (← `(⟨rfl, $(mkCIdent (array ++ `right))⟩))
  let f := root ++ Name.mkSimple name
  let vs := (List.range p.arity).toArray.map fun i => mkIdent (Name.mkSimple s!"v{i}")
  let fn ← Term.exprToSyntax (toExpr p)
  prove (f ++ `emitted) (← `(∀ {m : Type → Type} [Monad m] [LawfulMonad m] {V : Type} (rt : Runtime m V) ($vs* : V),
      $(mkCIdent f) rt $vs* = Prog.split rt $fn [$codes,*] [$vs,*]))
    (← `(by
      intros
      unfold $(mkCIdent f):ident
      split_simp
      first
        | done
        | rfl
        | (repeat' first
            | rfl
            | (refine congrArg (Bind.bind _) (funext fun _ => ?_))
            | (refine congrArg (Runtime.frame _ _) (funext fun _ => ?_))
            | (split <;> try split_simp))))
  let mut pures ← `(List.Forall₂.nil)
  for r in rights.reverse do pures ← `(List.Forall₂.cons $r $pures)
  let thm := f ++ `split_same
  prove thm (← `(∀ {X S : Type} (h : Host X S), h.Faithful $fn → ∀ $vs* : Value,
      $(mkCIdent f) h.runtime $vs* = h.whole [$vs,*]))
    (← `(fun h faithful $vs* => ($(mkCIdent (f ++ `emitted)) h.runtime $vs*).trans
      (split_sound $fn h faithful [$codes,*] $pures [$vs,*])))
  return ((← ppExpr (← getConstInfo thm).type).pretty, ← onlyStandard thm)

def asks (task : Json) : Bool := text (field task "certificate") "mode" == "split"

def certify (task : Json) (code : String) (elaborate : String → IO (Environment × Option String)) : IO Json := do
  let no (stage : String) (why : String) : Json :=
    .mkObj [("result", .bool true), ("accepted", .bool false), ("stage", stage), ("why", why)]
  let c := field task "certificate"
  let name := text c "function"
  match readSplit (field task "ast") name with
  | .error why => return no "function" why
  | .ok p =>
  if let some why := p.refusal name c then return no "certificate" why
  let (env, failed) ← elaborate code
  if let some why := failed then return no "emitted" why
  let core : Core.Context := { fileName := "<certify>", fileMap := default, maxHeartbeats := 400000000 }
  try
    let ((statement, axioms), _) ← ((proveSplit `PastaLean.User.Root name p).run'.run' {} {}).toIO core { env }
    return .mkObj [("result", .bool true), ("accepted", .bool true), ("function", (Repr.reprPrec p 0).pretty),
      ("theorem", statement), ("axioms", .arr (axioms.map fun a => .str a.toString)),
      ("premises", .arr #[.mkObj [("premise", .str "faithful-interpreter"), ("proved", .bool false), ("consistency", .str (toString ``faithful_met)), ("statement", .str
        "h.Faithful p, in the theorem: the interpreter that is called for the rest does what the function means (docs/split.md)")]])]
  catch e => return no "emitted" s!"not the function of the source: {e}"

end PastaLean.Strict.Splits
