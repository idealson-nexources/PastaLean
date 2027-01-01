import PastaLean.PyVerify.Strict.CallsTask
import PastaLean.PyVerify.Strict.BlocksSound

/-!
# Strict translation — the task `certify` for functions with branches, loops and item writes on the heap

As `CallsTask`, for the functions of `Blocks`: every function is read again from the IR, the certificate must say what
was read, and the kernel accepts one theorem for each function on the emitted text.
-/
set_option autoImplicit false

namespace PastaLean.Strict.Blocks
open Lean Meta Elab

deriving instance Lean.ToExpr for Bits.Op
deriving instance Lean.ToExpr for Term
deriving instance Lean.ToExpr for Res
deriving instance Lean.ToExpr for Source
deriving instance Lean.ToExpr for Block
deriving instance Lean.ToExpr for Fn

/-! ## Reading the IR -/

/-- A function that has been read. -/
structure Named where
  name : String
  params : Array String
  fn : Fn
  deriving Inhabited

inductive Kind | int | ints | rows | bool | flags
  deriving DecidableEq, Inhabited

/-- Evaluated twice, it is as evaluated once: a chain with such middles is an `and`. -/
def simple (j : Json) : Bool := kind j == "Name" || kind j == "Constant"

def Kind.of : Ty → Kind | .int => .int | .ints => .ints | .rows => .rows | .bool => .bool | .flags => .flags

structure Reader where
  function : String
  names : Array (String × Kind)
  /-- The slots that every path to this point has bound. -/
  bound : List Nat
  before : Array Named
  /-- Every function of the module: none of these names may be bound. -/
  module : Array String
  /-- How many loops this point is in. -/
  turns : Nat := 0
  obligations : Array Json := #[]
  writes : Array String := #[]
  /-- What was read, in the order of the source. -/
  said : String := ""

abbrev R := StateT Reader Read

def position (j : Json) : R (Nat × Nat) := do
  match (j.getObjValAs? Nat "_line").toOption, (j.getObjValAs? Nat "_col").toOption with
  | some l, some (c + 1) => return (l, c)
  | _, _ => throw "a node without position"

def find (j : Json) : R (Nat × Kind) := do
  unless kind j == "Name" do throw s!"a name where {kind j} is"
  let s ← get
  match s.names.findIdx? (·.1 == text j "id") with
  | some x =>
    unless s.bound.contains x do throw s!"unbound name {text j "id"}"
    return (x, s.names[x]!.2)
  | none => throw s!"unbound name {text j "id"}"

def slotAs (j : Json) (t : Kind) : R Nat := do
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
def kindOf (j : Json) : R Kind := do
  match kind j with
  | "Name" => return (← find j).2
  | "List" => return .ints
  | "Compare" | "BoolOp" => return .bool
  | "Constant" => return match field j "value" with | .bool _ => .bool | _ => .int
  | "UnaryOp" => return if text j "op" == "not" then .bool else .int
  | "Subscript" =>
    if kind (field j "value") == "Name" then match (← find (field j "value")).2 with
      | .rows => return .ints | .flags => return .bool | _ => pure ()
    return .int
  | "Call" =>
    let f := field j "func"
    if kind f == "Attribute" && kind (field f "value") == "Name" then if (← find (field f "value")).2 == .flags then return .bool
    if kind f == "Attribute" || text f "id" == "len" then return .int
    match (← callee j).2.fn.res with
    | .int => return .int | .ref => return .ints | .bool => return .bool | .none => throw "a call without result used as a value"
  | _ => return .int

def Term.text : Term → String
  | .lit n => toString n | .var x => s!"v{x}" | .neg a => s!"(-{a.text})"
  | .bin o a b => s!"({a.text} {match o with | .add => "+" | .sub => "-" | .mul => "*"} {b.text})"
  | .bits o a b => s!"({a.text} {match o with | .and => "&" | .or => "|" | .xor => "^"} {b.text})" | .pow a n => s!"({a.text} ** {n})"
  | .quo a b => s!"({a.text} // {b.text})" | .rem a b => s!"({a.text} % {b.text})"
  | .len a => s!"len({a.text})" | .rowCount x => s!"len(v{x})"
  | .item a k => s!"{a.text}[{k.text}]" | .pop a k => s!"{a.text}.pop({k.text})" | .row x k => s!"v{x}[{k.text}]"
  | .new a => s!"[{a.text}]" | .call f a => s!"f{f}({a.text})"
  | .nil => "" | .int a rest | .ref a rest | .holds a rest => s!"{a.text}, {rest.text}" | .rows x rest => s!"v{x}, {rest.text}"
  | .truth b => if b then "True" else "False"
  | .cmp o a b => s!"({a.text} {o.sign} {b.text})"
  | .flag x => s!"v{x}"
  | .chain a rest => s!"({a.text}{rest.text})" | .link o b rest => s!" {o.sign} {b.text}{rest.text}"
  | .last o b => s!" {o.sign} {b.text}"
  | .not a => s!"(not {a.text})" | .both a b => s!"({a.text} and {b.text})" | .either a b => s!"({a.text} or {b.text})"
  | .flagItem x k => s!"v{x}[{k.text}]" | .flagPop x k => s!"v{x}.pop({k.text})" | .flagSize x => s!"len(v{x})"
  | .flags x rest => s!"v{x}, {rest.text}"

def wrote (xs : Term) : R Unit := modify fun s => { s with writes := s.writes.push xs.text }

/-- The list of truth values that `j` names, if it is one. -/
def flagList? (j : Json) : R (Option Nat) := do
  unless kind j == "Name" do return none
  let (x, t) ← find j
  return if t == .flags then some x else none

mutual
/-- The index that is given to `pop`. -/
partial def readPop (j : Json) : R Term := do
  unless isEmpty (field j "keywords") do throw "call"
  match items j "args" with
  | #[] => pure (.neg (.lit 1)) | #[a] => readInt a | _ => throw "number of arguments of pop"

partial def readInt (j : Json) : R Term := do
  match kind j with
  | "Constant" => return .lit (← readNat j)
  | "Name" => return .var (← slotAs j .int)
  | "UnaryOp" =>
    let a ← readInt (field j "operand")
    match text j "op" with
    | "neg" => return .neg a
    | "invert" => return .bin .sub (.neg a) (.lit 1)
    | o => throw s!"operator {o}"
  | "BinOp" => return ← readOp (text j "op") (← readInt (field j "left")) (← readInt (field j "right"))
  | "Subscript" => return .item (← readRefTerm (field j "value")) (← readInt (field j "slice"))
  | "Call" =>
    let f := field j "func"
    if kind f == "Attribute" && text f "attr" == "pop" then
      let xs ← readRefTerm (field f "value")
      wrote xs
      return .pop xs (← readPop j)
    if text f "id" == "len" then
      unless kind f == "Name" do throw "call"
      let a ← plainCall j
      if kind a == "Name" then
        if let (x, .rows) ← find a then return .rowCount x
        if let some x ← flagList? a then return .flagSize x
      return .len (← readRefTerm a)
    readCall .int j
  | k => throw s!"expression {k}"

partial def readOp (o : String) (a b : Term) : R Term := match o with
  | "add" => return .bin .add a b | "sub" => return .bin .sub a b | "mul" => return .bin .mul a b
  | "floordiv" => return .quo a b | "mod" => return .rem a b
  | "bitand" | "and" => return .bits .and a b | "bitor" | "or" => return .bits .or a b | "bitxor" | "xor" => return .bits .xor a b
  | o => do
    -- Python: `a << n` is `a * 2 ** n`, and `a >> n` is `a // 2 ** n`; a negative `n` raises, or gives a float.
    let .lit n := b | throw s!"operator {o}, by what is no constant"
    unless 0 ≤ n && n ≤ 1024 do throw s!"operator {o}, by {n}"
    match o with
    | "lshift" => return .bin .mul a (.lit (2 ^ n.toNat)) | "rshift" => return .quo a (.lit (2 ^ n.toNat))
    | "pow" => return .pow a n.toNat | o => throw s!"operator {o}"

partial def readRefTerm (j : Json) : R Term := do
  match kind j with
  | "Name" => return .var (← slotAs j .ints)
  | "Subscript" => return .row (← slotAs (field j "value") .rows) (← readInt (field j "slice"))
  | "List" =>
    let as ← (items j "elts").toList.mapM readInt
    return .new (as.foldr Term.int .nil)
  | "Call" => readCall .ref j
  | k => throw s!"{k} where a list is expected"

partial def readBool (j : Json) : R Term := do
  match kind j with
  | "Constant" =>
    let .bool b := field j "value" | throw "a truth value is expected"
    return .truth b
  | "Name" => return .flag (← slotAs j .bool)
  | "Compare" => return .cmp (← readRel j) (← readInt (field j "left")) (← readInt (field j "right"))
  | "UnaryOp" =>
    unless text j "op" == "not" do throw s!"operator {text j "op"}"
    return .not (← readBool (field j "operand"))
  | "BoolOp" =>
    let parts := items j "values"
    if field j "_chain" == .bool true && !(parts.extract 1).all (simple <| field · "left") then
      -- `a < b` and `b < c`, where `b` is one part of the source.
      for (p, q) in parts.zip (parts.extract 1) do unless field p "right" == field q "left" do throw "a comparison of several parts"
      unless parts.all (kind · == "Compare") && text j "op" == "and" do throw "a comparison of several parts"
      let first ← readInt (field parts[0]! "left")
      let links ← parts.toList.mapM fun p => return (← readRel p, ← readInt (field p "right"))
      let (o, b) :: init := links.reverse | throw "BoolOp"
      return .chain first (init.foldl (fun rest (o, b) => .link o b rest) (.last o b))
    let o ← match text j "op" with | "and" => pure Term.both | "or" => pure Term.either | o => throw s!"operator {o}"
    let last :: init := (← (items j "values").toList.mapM readBool).reverse | throw "BoolOp"
    return init.foldl (fun rest a => o a rest) last
  | "Subscript" =>
    let some x ← flagList? (field j "value") | throw "a truth value is expected"
    return .flagItem x (← readInt (field j "slice"))
  | "Call" =>
    let f := field j "func"
    if kind f == "Attribute" && text f "attr" == "pop" then
      let some x ← flagList? (field f "value") | throw "a truth value is expected"
      wrote (.var x)
      return .flagPop x (← readPop j)
    readCall .bool j
  | k => throw s!"{k} where a truth value is expected"

partial def readRel (j : Json) : R Rel := match text j "op" with
  | "lt" => return .lt | "le" => return .le | "gt" => return .gt | "ge" => return .ge
  | "eq" => return .eq | "ne" => return .ne | o => throw s!"comparison {o}"

partial def readCall (res : Res) (j : Json) : R Term := do
  let (n, g) ← callee j
  unless g.fn.res == res do throw s!"the result of {g.name}"
  return .call n (← readArgs j g)

/-- The arguments, one for each parameter, each with its obligation. -/
partial def readArgs (j : Json) (g : Named) : R Term := do
  let args := items j "args"
  unless args.size == g.params.size do throw s!"number of arguments of {g.name}"
  let (line, col) ← position j
  for i in [0:args.size] do
    let (l, c) ← position args[i]!
    modify fun s => { s with obligations := s.obligations.push <| .arr #[
      s!"{s.function}@{line}:{col}/{i}", g.name, g.params[i]!, Calls.conclusion (g.fn.params[i]!), l, c] }
  let terms ← (args.toList.zip g.fn.params).mapM fun (a, t) => do
    let u ← kindOf a
    unless .of t == u do
      throw s!"argument-type-unjustified: {Calls.conclusion t} at {(← position a).1}:{(← position a).2}"
    match t with
    | .int => let v ← readInt a; return (Term.int v ·)
    | .ints => let v ← readRefTerm a; return (Term.ref v ·)
    | .rows => let x ← slotAs a .rows; return (Term.rows x ·)
    | .bool => let v ← readBool a; return (Term.holds v ·)
    | .flags => let x ← slotAs a .flags; return (Term.flags x ·)
  return terms.foldr (· ·) .nil
end

def bindName (j : Json) (t : Kind) : R Nat := do
  unless kind j == "Name" do throw "target"
  let n := text j "id"
  let s ← get
  if s.module.contains n || fixedNames.contains n then throw s!"name-capture: {n}"
  let x ← match s.names.findIdx? (·.1 == n) with
    | some x => if s.names[x]!.2 == t then pure x else throw s!"{n} has another type"
    | none => modifyGet fun s => (s.names.size, { s with names := s.names.push (n, t) })
  modify fun s => { s with bound := if s.bound.contains x then s.bound else x :: s.bound }
  return x

def say (t : String) : R Unit := modify fun s => { s with said := s.said ++ t }

/-- Does a turn of the loop with this body leave it? -/
def Block.breaks : Block → Bool
  | .stop => true
  | .set _ _ k | .bind _ _ k | .mark _ _ k | .push _ _ k | .remove _ _ k | .flagPush _ _ k | .put _ _ _ k | .flagPut _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
  | .drop _ k => k.breaks
  | .ite _ a b | .loopElse _ _ _ _ a b | .loopElseOut _ _ _ _ _ a b => a.breaks || b.breaks
  | .loop _ _ _ _ k | .loopOut _ _ _ _ _ k => k.breaks
  | _ => false

/-- The kind of the results that a turn of the loop with this body gives, when it may end the function. -/
def Block.leaves : Block → Option Res
  | .out r _ | .loopOut r .. | .loopElseOut r .. => some r
  | .set _ _ k | .bind _ _ k | .mark _ _ k | .push _ _ k | .remove _ _ k | .flagPush _ _ k | .put _ _ _ k | .flagPut _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
  | .drop _ k | .loop _ _ _ _ k => k.leaves
  | .ite _ a b | .loopElse _ _ _ _ a b => a.leaves <|> b.leaves
  | _ => none

/-- What a list of statements does before `k`, the rest. -/
abbrev Part := Block → Block

def Source.text : Source → String
  | .range n => s!"range({n.text})" | .items xs => xs.text | .kept xs => s!"kept({xs.text})"
  | .steps a b s => s!"range({a.text}, {b.text}, {s.text})"
  | .numbered _ xs a => s!"enumerate({xs.text}, {a.text})" | .numberedKept _ xs a => s!"enumerate(kept({xs.text}), {a.text})"
  | .during c => c.text | .marks x => s!"v{x}" | .marksKept x => s!"kept(v{x})"

/-- The functions read so far, as `Known` has them. -/
def Reader.fns (s : Reader) : List Fn := (s.before.toList.map (·.fn)).reverse

/-- `body` read from the names bound here; those that it binds are bound after it only if `keep`. -/
def inside {α : Type} (body : R α) : R (α × List Nat) := do
  let old := (← get).bound
  let a ← body
  let new := (← get).bound
  modify fun s => { s with bound := old }
  return (a, new)

mutual
partial def readParts : List Json → R Part
  | [] => return id
  | j :: rest => do
    let first ← readPart j rest.isEmpty
    let rest ← readParts rest
    return first ∘ rest

/-- One statement; `last` when nothing follows it in its block. -/
partial def readPart (j : Json) (last : Bool) : R Part := do
  match kind j with
  | "Pass" | "Comment" => return id
  | "Return" =>
    unless last do throw "code after return"
    let v := field j "value"
    let inTurn := (← get).turns > 0
    if isEmpty v then say "return; "; return fun _ => if inTurn then .out .none .nil else .ret
    let (a, b, r) ← match ← kindOf v with
      | .int => do let a ← readInt v; pure (a, Block.retInt a, Res.int)
      | .ints => do let a ← readRefTerm v; pure (a, Block.retRef a, Res.ref)
      | .bool => do let a ← readBool v; pure (a, Block.retBool a, Res.bool)
      | .rows => throw "a list of lists is returned"
      | .flags => throw "a list of truth values is returned"
    say s!"return {a.text}; "
    return fun _ => if inTurn then .out r a else b
  | "Raise" =>
    unless last do throw "code after raise"
    match readExit ⟨#[], #[]⟩ j with
    | .ok (.raise m) => say s!"raise ValueError {m}; "; return fun _ => .raise m
    | .error e => throw e
    | _ => throw "raise"
  | "Break" => unless last do throw "code after break"
               say "break; "; return fun _ => .stop
  | "Continue" => unless last do throw "code after continue"
                  say "continue; "; return fun _ => .next
  | "Assign" =>
    let v := field j "value"
    let x := field j "target"
    if kind x == "Subscript" then
      if let some y ← flagList? (field x "value") then
        let a ← readBool v
        let i ← readInt (field x "slice")
        wrote (.var y)
        say s!"v{y}[{i.text}] = {a.text}; "
        return .flagPut y i a
      let a ← readInt v
      let xs ← readRefTerm (field x "value")
      let i ← readInt (field x "slice")
      wrote xs
      say s!"{xs.text}[{i.text}] = {a.text}; "
      return .put xs i a
    let ty := field j "_decl_ty"
    match ← kindOf v with
    | .int =>
      unless isEmpty ty || isInt ty do throw "type of a local"
      let a ← readInt v
      let x ← bindName x .int
      say s!"v{x} = {a.text}; "
      return .set x a
    | .ints =>
      unless isEmpty ty || isInts ty do throw "type of a local"
      let a ← readRefTerm v
      let x ← bindName x .ints
      say s!"v{x} = {a.text}; "
      return .bind x a
    | .bool =>
      unless isEmpty ty || kind ty == "Name" && text ty "id" == "bool" do throw "type of a local"
      let a ← readBool v
      let x ← bindName x .bool
      say s!"v{x} = {a.text}; "
      return .mark x a
    | .rows => throw "a second name for a list of lists"
    | .flags => throw "a second name for a list of truth values"
  | "AugAssign" =>
    let x := field j "target"
    if kind x == "Subscript" then
      let xs ← readRefTerm (field x "value")
      let i ← readInt (field x "slice")
      let o ← match text j "op" with
        | "add" => pure Op.add | "sub" => pure Op.sub | "mul" => pure Op.mul | o => throw s!"operator {o} on an item"
      let a ← readInt (field j "value")
      wrote xs
      say s!"{xs.text}[{i.text}] {match o with | .add => "+" | .sub => "-" | .mul => "*"}= {a.text}; "
      return .change o xs i a
    let x ← slotAs x .int
    let a ← readOp (text j "op") (.var x) (← readInt (field j "value"))
    say s!"v{x} = {a.text}; "
    return .set x a
  | "Expr" =>
    let call := field j "value"
    let f := field call "func"
    unless kind call == "Call" do throw s!"statement {kind call}"
    if kind f == "Attribute" then
      if text f "attr" == "pop" then
        if (← flagList? (field f "value")).isSome then throw "a truth value taken out and not used"
        let a ← readInt call
        say s!"{a.text}; "
        return .drop a
      unless ["append", "remove"].contains (text f "attr") do throw s!"method {text f "attr"}"
      let a ← plainCall call
      if let some y ← flagList? (field f "value") then
        unless text f "attr" == "append" do throw s!"{text f "attr"} on a list of truth values"
        wrote (.var y)
        let a ← readBool a
        say s!"v{y}.append({a.text}); "
        return .flagPush y a
      let xs ← readRefTerm (field f "value")
      wrote xs
      let a ← readInt a
      say s!"{xs.text}.{text f "attr"}({a.text}); "
      return if text f "attr" == "append" then .push xs a else .remove xs a
    let (n, g) ← callee call
    let as ← readArgs call g
    say s!"f{n}({as.text}); "
    return .call g.fn.res n as
  | "If" =>
    let c ← readBool (field j "test")
    say s!"if {c.text}: ["
    let (yes, a) ← inside (readParts (items j "body").toList)
    say "] else: ["
    let (no, b) ← inside (readParts (items j "orelse").toList)
    say "]; "
    -- A branch that does not go on binds nothing for what follows.
    let ends (js : Array Json) := js.back?.any fun j => ["Return", "Raise", "Break", "Continue"].contains (kind j)
    let after := if ends (items j "body") then b else if ends (items j "orelse") then a else a.filter b.contains
    modify fun s => { s with bound := after }
    return fun k => .ite c (yes k) (no k)
  | "For" | "While" =>
    let r := field j "iter"
    -- `numbered`: the pair of names that `enumerate` binds.
    let (src, names) ← if kind j == "While" then
        pure (Source.during (← readBool (field j "test")), #[])
      else if kind r == "Range" then
        unless text (field r "func") "id" == "range" && isEmpty (field r "keywords") do throw "loop"
        let src ← match items r "args" with
          | #[n] => Source.range <$> readInt n
          | #[a, b] => do pure (Source.steps (← readInt a) (← readInt b) (.lit 1))
          | #[a, b, s] => do pure (Source.steps (← readInt a) (← readInt b) (← readInt s))
          | _ => throw "number of arguments of range"
        pure (src, #[field j "target"])
      else if kind r == "Call" && text (field r "func") "id" == "enumerate" then
        unless kind (field r "func") == "Name" && kind (field j "target") == "Tuple" do throw "loop"
        let names := items (field j "target") "elts"
        unless names.size == 2 do throw "target"
        let named := field r "keywords"
        let (xs, start) ← match items r "args", field named "start" with
          | #[xs], .null => unless isEmpty named do throw "call"
                            pure (xs, none)
          | #[xs], a => unless named == Json.mkObj [("start", a)] do throw "call"
                        pure (xs, some a)
          | #[xs, a], .null => unless isEmpty named do throw "call"
                               pure (xs, some a)
          | _, _ => throw "number of arguments of enumerate"
        let xs ← readRefTerm xs
        let a ← match start with | some a => readInt a | none => pure (.lit 0)
        pure (.numbered 0 xs a, names)
      else if let some x ← flagList? r then pure (Source.marks x, #[field j "target"])
      else pure (Source.items (← readRefTerm r), #[field j "target"])
    let kindBound : Kind := if src matches .marks _ then .bool else .int
    let old := (← get).bound
    let said := (← get).said
    modify fun s => { s with said := "", turns := s.turns + 1 }
    let ((is, body), _) ← inside do return (← names.mapM (bindName · kindBound), ← readParts (items j "body").toList)
    let i := is.back?.getD 0
    if is.size == 2 && is[0]! == i then throw "one name for the number and the item"
    let body := body .next
    let fns := (← get).fns
    let quiet := body.quiet ⟨[], [], [], [], fns, []⟩
    let src := match src with
      | .items xs => if quiet then .kept xs else src
      | .marks x => if quiet then .marksKept x else src
      | .numbered _ xs a => if quiet && a.quiet ⟨[], [], [], [], fns, []⟩ then .numberedKept is[0]! xs a else .numbered is[0]! xs a
      | _ => src
    let head := if is.isEmpty then "while" else s!"for {", ".intercalate (is.toList.map (s!"v{·}"))} in"
    modify fun s => { s with turns := s.turns - 1, said := said ++ s!"{head} {src.text}: [" ++ s.said ++ "]" }
    let names := (← get).names
    let state := (List.range names.size).filterMap fun x =>
      if old.contains x && (is.toList ++ body.sets).contains x then some (x, names[x]!.2 == .bool) else none
    if let .during c := src then
      let refs := (List.range names.size).filter fun x => names[x]!.2 == .ints
      unless c.finishes ⟨[], [], refs, [], fns, []⟩ state body do throw "a while whose end is not proved"
    let other := (items j "orelse").toList
    let loop := match body.leaves with | none => Block.loop i src state body | some r => .loopOut r i src state body
    let loopElse := match body.leaves with | none => Block.loopElse i src state body | some r => .loopElseOut r i src state body
    if other.isEmpty then say "; "; return loop
    say " else: ["
    let (other, _) ← inside (readParts other)
    say "]; "
    -- Without a `break` the `else` is what comes next.
    return if body.breaks then fun k => loopElse (other k) k else fun k => loop (other k)
  | k => throw s!"statement {k}"
end

structure File where
  fns : Array Named
  bodies : Array Json
  obligations : Array Json

/-- What a path can hold twice is held twice: too many branches one after the other are refused. -/
def Block.size : Block → Nat
  | .set _ _ k | .bind _ _ k | .mark _ _ k | .push _ _ k | .remove _ _ k | .flagPush _ _ k | .put _ _ _ k | .flagPut _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
  | .drop _ k => k.size + 1
  | .ite _ a b => a.size + b.size + 1
  | .loop _ _ _ a k | .loopOut _ _ _ _ a k => a.size + k.size + 1
  | .loopElse _ _ _ a k b | .loopElseOut _ _ _ _ a k b => a.size + k.size + b.size + 1
  | _ => 1

def isBool (j : Json) : Bool := kind j == "Name" && text j "id" == "bool"

def isBools (j : Json) : Bool :=
  kind j == "Subscript" && text (field j "value") "id" == "list" && isBool (field j "slice")

def readRes (j : Json) : Read Res :=
  if isInt j then .ok .int else if isInts j then .ok .ref else if isBool j then .ok .bool
  else if kind j == "Constant" && isEmpty (field j "value") then .ok .none else .error "return type"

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
    let types ← h.annotations.mapM fun j => if isBool j then .ok .bool else if isBools j then .ok .flags else readTy j
    let start : Reader := { function := name, names := h.names.zip (types.map .of), bound := List.range types.size, before := file.fns, module }
    let (part, s) ← (readParts h.body).run start
    let fn : Fn := ⟨types.toList, ← readRes h.returns, part .ret⟩
    if fn.body.size > 400 then throw "too many paths"
    file := ⟨file.fns.push ⟨name, h.names, fn⟩,
      file.bodies.push (.arr #[name, s.said, .arr (s.writes.map .str)]), file.obligations ++ s.obligations⟩
  return file

/-! ## The certificate -/

def Term.any (p : Term → Bool) (a : Term) : Bool := p a || match a with
  | .neg a | .pow a _ | .len a | .new a | .call _ a | .row _ a | .rows _ a | .not a | .last _ a | .flagItem _ a | .flagPop _ a | .flags _ a => a.any p
  | .bin _ a b | .bits _ a b | .item a b | .int a b | .ref a b | .holds a b | .quo a b | .rem a b | .pop a b | .cmp _ a b | .both a b
  | .either a b | .chain a b | .link _ a b => a.any p || b.any p
  | _ => false

def Source.any (p : Term → Bool) : Source → Bool
  | .range a | .items a | .kept a | .during a => a.any p
  | .steps a b s => a.any p || b.any p || s.any p
  | .numbered _ xs a | .numberedKept _ xs a => xs.any p || a.any p
  | .marks _ | .marksKept _ => false
def Source.ranges : Source → Bool | .range _ | .steps .. => true | _ => false
def Source.numbers : Source → Bool | .numbered .. | .numberedKept .. => true | _ => false

/-- Does some step of the block satisfy `q`, or some term of it `p`? -/
def Block.any (q : Block → Bool) (p : Term → Bool) (b : Block) : Bool := q b || match b with
  | .set _ a k | .bind _ a k | .mark _ a k | .call _ _ a k | .drop a k | .flagPush _ a k => a.any p || k.any q p
  | .push a b k | .remove a b k | .flagPut _ a b k => a.any p || b.any p || k.any q p
  | .put a b c k | .change _ a b c k => a.any p || b.any p || c.any p || k.any q p
  | .ite c a b => c.any p || a.any q p || b.any q p
  | .loop _ s _ a k | .loopOut _ _ s _ a k => s.any p || a.any q p || k.any q p
  | .loopElse _ s _ a k b | .loopElseOut _ _ s _ a k b => s.any p || a.any q p || k.any q p || b.any q p
  | .retInt a | .retRef a | .retBool a | .out _ a => a.any p
  | _ => false

/-- What the caller of the entry must establish; the names are those of `Calls.File.facts`. -/
def File.facts (file : File) (entry : Named) : List Json :=
  let one (k : String) (c : Bool) : List Json := if c then [.arr #[k]] else []
  let step (q : Block → Bool) := file.fns.any (·.fn.body.any q fun _ => false)
  let term (p : Term → Bool) := file.fns.any (·.fn.body.any (fun _ => false) p)
  let calls := term (· matches .call ..) || step (· matches .call ..)
  entry.fn.params.mapIdx (fun i t => .arr #[Calls.conclusion t, i])
    ++ one "builtin-len" (term (· matches .len _ | .rowCount _ | .flagSize _))
    ++ one "builtin-range" (step fun | .loop _ s .. | .loopElse _ s .. | .loopOut _ _ s .. | .loopElseOut _ _ s .. => s.ranges | _ => false)
    ++ one "builtin-enumerate" (step fun | .loop _ s .. | .loopElse _ s .. | .loopOut _ _ s .. | .loopElseOut _ _ s .. => s.numbers | _ => false)
    ++ one "builtin-ValueError" (step (· matches .raise _))
    ++ one "append-succeeds" (step (· matches .push .. | .flagPush ..))
    ++ one "allocation-unobserved" (term (· matches .new _))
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

open Lean.Elab.Tactic in
/-- As `Lists.closeHeap`, and two loops are compared by one turn of each. Both sides are walked together, and simplified again
only where they have not the same form (`fresh`: that is done): what is known there may decide a condition. -/
partial def close (simplify : TacticM Unit) (fuel : Nat) (fresh : Bool := false) : TacticM Unit := do
  for g in (← getUnsolvedGoals) do
    setGoals [g]
    if fuel = 0 then throwError "too many steps"
    let saved ← saveState
    let same ← try
        evalTactic (← `(tactic| with_reducible first
          | (refine loop_congr (fun _ _ => ?_) (fun _ => ?_))
          | (refine loop_last (fun _ _ => ?_))
          | (refine ite_both (fun _ => ?_) (fun _ => ?_))
          | (refine congrArg (Bind.bind _) (funext fun _ => ?_))
          | rfl))
        pure true
      catch _ => saved.restore; pure false
    if same then close simplify (fuel - 1)
    else if !fresh then simplify; close simplify (fuel - 1) true
    else
      -- `3 + 2 = 0`: the emitted division by constants does not look whether it fails.
      try evalTactic (← `(tactic| first | contradiction | (exfalso; omega) | blocks_side | split))
      catch _ =>
        saved.restore
        throwError "a step of the emitted program is not the one of the source: {g}"
      for g in (← getUnsolvedGoals) do
        setGoals [g]
        simplify
        close simplify (fuel - 1) true
  setGoals []

def resField : Res → Name
  | .int => ``Meaning.int | .ref => ``Meaning.ref | .bool => ``Meaning.bool | .none => ``Meaning.unit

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
  let val := if own then root ++ `Val else ``Calls.Blank
  let ints ← match ← trySynthInstance (← mkAppM ``Storable #[mkConst val, listOf (mkConst ``Int)]) with
    | .some i => pure i
    | _ => mkAppOptM ``intsAsInt #[mkConst val, none]
  -- The emitted function as an action; one that touches no memory is emitted as a value.
  let called (f : Name) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
    let e := mkAppN (mkConst f) xs
    let t ← whnfR (← inferType e)
    if t.isAppOfArity ``HeapM 2 then return e
    unless t.isConstOf ``Int || t.isConstOf ``Bool || t.isConstOf ``Unit || t.isConstOf ``PUnit do throwError "{f} has the type {t}"
    mkAppOptM ``Pure.pure #[mkApp (mkConst ``HeapM) (mkConst val), none, none, e]
  let rows ← match ← trySynthInstance (← mkAppM ``Storable #[mkConst val, leanTy .rows |>.appArg!]) with
    | .some i => pure i
    | _ => mkAppOptM ``rowsAsInts #[mkConst val, ints]
  let flags ← match ← trySynthInstance (← mkAppM ``Storable #[mkConst val, leanTy .flags |>.appArg!]) with
    | .some i => pure i
    | _ => mkAppOptM ``flagsAsInts #[mkConst val, ints]
  let tableOf (n : Nat) := mkAppN (mkConst ``table) #[mkConst val, ints, rows, flags, toExpr (file.fold n)]
  let whole := tableOf file.fns.size
  let apply (m : Lean.Expr) (res : Res) (args : Lean.Expr) := mkAppM (resField res) #[m, args]
  let mut done : Array (String × Name) := #[]
  for h : n in [0:file.fns.size] do
    let g := file.fns[n]
    let f := root ++ Name.mkSimple g.name
    let res := g.fn.res
    -- With `T` for the functions before, and what is known of them.
    let tableTy := mkApp (mkConst ``Table) (mkConst val)
    let known (T : Lean.Expr) (i : Nat) : MetaM Lean.Expr := do
      let c := file.fns[i]!
      withArgs c.fn fun ys args => do
        mkForallFVars ys (← mkEq (← apply (mkApp T (mkNatLit i)) c.fn.res args)
          (← called (root ++ Name.mkSimple c.name) ys))
    let same ← withLocalDeclD `T tableTy fun T => do
      withLocalDeclsD ((Array.range n).map fun i => (Name.mkSimple s!"h{i}", fun _ => known T i)) fun hs => do
        withArgs g.fn fun xs args => do
          let right ← apply (mkAppN (mkConst ``Fn.meaning) #[mkConst val, ints, rows, flags, T, toExpr g.fn]) res args
          let goalTy ← mkEq (← called f xs) right
          Meta.check goalTy
          let goal ← mkFreshExprMVar goalTy
          let m ← goal.mvarId!.deltaTarget (· == f)
          -- An instance that `do` has elaborated late holds the `have`s and the hypotheses of the branch around it.
          let m ← m.replaceTargetDefEq (← Core.betaReduce (← zetaReduce (← instantiateMVars (← m.getType))))
          let simplify : Lean.Elab.Tactic.TacticM Unit := do
            for t in [← `(tactic| blocks_lift), ← `(tactic| blocks_truth), ← `(tactic| blocks_simp)] do
              if (← Lean.Elab.Tactic.getUnsolvedGoals).isEmpty then return
              try Lean.Elab.Tactic.evalTactic t
              catch e =>
                let why ← e.toMessageData.toString
                unless (why.splitOn "made no progress").length > 1 do throwError "simplification: {why}"
          let rest ← (Term.withSynthesize (Lean.Elab.Tactic.run m do
            simplify
            Term.withoutErrToSorry <| Lean.Elab.Tactic.withoutRecover <| close simplify 512)).run'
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
    apart := apart ++ [← cellsApart (root ++ `file) (mkAppN (mkConst ``Calls.Apart) #[mkConst val, ints, rows])]
  if file.fns.any (·.fn.params.contains .flags) then
    apart := apart ++ [← cellsApart (root ++ `file) (mkAppN (mkConst ``FlagsApart) #[mkConst val, ints, rows, flags])]
  let params := ((file.fns.find? (·.name == entry)).map (·.fn.params)).getD []
  let plain := (file.fns.find? (·.name == entry)).any (·.fn.plain)
  let heap := mkAppN (mkConst ``sampleHeap) #[mkConst val, ints, rows, flags]
  let fit := mkAppN (mkConst ``Fit) #[mkConst val, ints, rows, flags, .lam `a (mkConst ``Nat) (mkConst ``False) .default, mkConst ``Bool.false, heap]
  let holds ← mkAppM ``List.Forall₂ #[fit, ← mkAppM ``List.map #[mkConst ``Calls.sampleArg, toExpr params], toExpr params]
  return (done, apart, ← hypotheses (root ++ `file) (mkAppN (mkConst ``premises_hold) #[mkConst val, ints, rows, flags, toExpr params]) holds apart
    "a list [5] at 0, a list at 1 that has it as its only item, a list [True] at 2; each parameter gets the one of its type, each int 3, each bool True" plain)

def asks (task : Json) : Bool := text (field task "certificate") "rule" == "blocks"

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
  let core : Core.Context := { fileName := "<certify>", fileMap := default, maxHeartbeats := 400000000, maxRecDepth := 4096 }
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

end PastaLean.Strict.Blocks
