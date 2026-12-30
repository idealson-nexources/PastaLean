import PastaLean.PyGens.Basic
import PastaLean.PyGens.Core.Utils

namespace PastaLean

open Lean Elab Term Meta

/-- Under `--heap`, a comparison with a container held by reference. `is` compares the references; `in` looks
into the content; `==` compares two contents that hold no reference themselves, and is refused otherwise. -/
def heapCompareTerm? (op : String) (leftJson rightJson : Json) : PygenM (Option (TSyntax `term)) := do
  unless ← getHeapMode do return none
  let right? ← heapContainerRef? rightJson
  match op with
  | "in" | "notin" =>
      let some right := right? | return none
      let t ← `($(mkIdent ``pyContains) (← PastaLean.readRefM $right) $(← getCode leftJson `term))
      return some (← if op == "in" then pure t else `(! $t))
  | "eq" | "ne" =>
      let some left ← heapContainerRef? leftJson | return none
      let some right := right? | return none
      let t ← `(PastaLean.pySameContent (← PastaLean.readRefM $left) (← PastaLean.readRefM $right))
      return some (← if op == "eq" then pure t else `(! $t))
  | "lt" | "gt" | "le" | "ge" =>
      if right?.isSome || (← heapContainerRef? leftJson).isSome then
        throwError "heap mode: an ordering of containers is not supported"
      return none
  | _ => return none

/-- Under `--heap`, `a < f() <= b` where a middle part awaits: each part once, and none after a comparison that is
false. `code` lowers a part. -/
def chainTerm? (json : Json) (code : Json → PygenM (TSyntax `term)) : PygenM (Option (TSyntax `term)) := do
  unless (← getHeapMode) && json.getObjValAs? Bool "_chain" == .ok true do return none
  let links := (json.getObjValAs? (Array Json) "values").toOption.getD #[]
  let part (j : Json) (k : String) := (j.getObjVal? k).toOption.getD .null
  let some first := links[0]? | return none
  let (head, rights) ← withTruthinessContext false <| withPropCondition false do
    return (← code (part first "left"), ← links.mapM fun l => code (part l "right"))
  unless (rights.pop.any (syntaxHasLift ·.raw)) do return none
  for l in links do
    let op := (l.getObjValAs? String "op").toOption.getD ""
    unless ["lt", "le", "gt", "ge", "eq", "ne"].contains op && (← heapContainerRef? (part l "left")).isNone
        && (← heapContainerRef? (part l "right")).isNone && (l.getObjVal? "_dunder_class").toOption.isNone do
      throwError "heap mode: a comparison of several parts whose middle has an effect is supported between numbers and strings only"
  let name (i : Nat) := mkIdent (.mkSimple s!"p'_part_{i}")
  let mut rest : Option (TSyntax `term) := none
  for i in (List.range links.size).reverse do
    let l := links[i]!
    let .ok op := l.getObjValAs? String "op" | return none
    let here := if i + 1 == links.size then rights[i]! else name (i + 1)
    let holds ← withPropCondition false <|
      compareApplyTerm op (part l "left") (name i) here (rightJson := some (part l "right"))
    rest := some (← match rest with
      | none => `(do pure $holds)
      | some t => `(do
          let $(name (i + 1)) := $(rights[i]!)
          if $holds then $t:term else pure false))
  let some t := rest | return none
  return some (← `((← do
    let $(name 0) := $head
    $t:term)))

@[pygen "Compare"]
def compareSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => do
    let .ok op := json.getObjValAs? String "op" | throwError
      s!"Compare node does not have an 'op' field or it is not a string: {json}"
    let .ok leftJson := json.getObjValAs? Json "left" | throwError
      s!"Compare node does not have a 'left' field or it is not a JSON value: {json}"
    let .ok rightJson := json.getObjValAs? Json "right" | throwError
      s!"Compare node does not have a 'right' field or it is not a JSON value: {json}"
    -- `type(x) == int` / `type(x) != int`: when one operand is a `type(...)` call, the bare type-name
    -- on the other side lowers to its `PyTypeName` tag (so `pyType x == PyTypeName.int` compares).
    let typeCmp := isTypeCall leftJson || isTypeCall rightJson
    let sideCode (j : Json) : PygenM (TSyntax `term) := do
      if typeCmp then
        match ← pyTypeNameTag? j with | some t => pure t | none => getCode j `term
      else getCode j `term
    if let some t ← heapCompareTerm? op leftJson rightJson then return t
    let leftCode ← sideCode leftJson
    let rightCode ← sideCode rightJson
    -- A `type(x) == T` check is a runtime `Bool` (never a proof goal), and `PyType` has `BEq` but no
    -- `DecidableEq`, so force the Bool `==`/`!=` form rather than the prop `=`/`≠` exact mode would emit.
    if typeCmp then
      return ← withPropCondition false (compareApplyTerm op leftJson leftCode rightCode
        (rightJson := some rightJson))
    let classCmp := json.getObjValAs? Bool "_class_cmp" == .ok true
    if let some t ← raisingCompareTerm? json leftCode rightCode then return t
    compareApplyTerm op leftJson leftCode rightCode (rightJson := some rightJson) (classCmp := classCmp)
  | _, _ => throwError s!"Unsupported syntax category for Compare node"

@[pygen "BoolOp"]
def boolOpSyntax : (kind : SyntaxNodeKind) → Json →
    PygenM (TSyntax kind)
  | `term, json => do
    let .ok op := json.getObjValAs? String "op" | throwError
      s!"BoolOp node does not have an 'op' field or it is not a string: {json}"
    let .ok valuesJson := json.getObjValAs? Json "values" | throwError
      s!"BoolOp node does not have a 'values' field or it is not a JSON value: {json}"
    if let some t ← chainTerm? json (getCode · `term) then return t
    -- A test position (`while`/`if`/assert) or a truthiness context (`any(…)`/`all(…)`) sets this;
    -- there `and`/`or` must stay a `Bool` connective, never the value form (a `while` cond needs
    -- `Bool`, and `any(list and bool for …)` would otherwise have mismatched value-form branches).
    let inCondition := (← getPropCondition) || (← getTruthinessContext)
    -- In exact `Prop` positions, `and`/`or` become `∧`/`∨`; otherwise lower to `Bool`. A truthiness
    -- context stays `Bool` (it does NOT force `Prop`) — so `any(a == b for …)` is `List Bool`.
    let opProp := (← getPropCondition) && (← numericModeIsExact)
    -- `a or b` / `a and b` on NON-boolean operands returns the deciding *operand*, not a `Bool`
    -- (`[…] or [0]` yields the list, `x or 0` the number) — but only in a VALUE position; a
    -- condition keeps the `Bool` connective. Only all-boolean operands are a real connective.
    let allBool := match valuesJson with
      | .arr arr => arr.all conditionIsBoolean
      | _ => false
    if !inCondition && !allBool then
      return ← boolOpValueTerm json
    -- Each `and`/`or` operand is a truthiness context, so non-booleans must be coerced with `pyTruthy`.
    -- Mark it as such while lowering so a NESTED BoolOp operand (`a or (b and c)`) also stays in the
    -- Bool/Prop connective form instead of falling to the value form — the value form would leave a
    -- non-`Bool` inner operand (`… and y%100`) to be mis-coerced by the enclosing connective.
    let lowerOperand (valueJson : Json) : PygenM (TSyntax `term) := do
      let code ← withTruthinessContext true (withPropCondition opProp (getCode valueJson `term))
      if conditionIsBoolean valueJson then pure code
      -- An `all`/`any` operand of a contract's `and`/`or` is already a `Prop` (a quantifier), so
      -- coercing it would be a type error.
      else if opProp && isQuantifiedAllAnyJson valueJson then pure code
      else if opProp then `($(mkIdent ``PastaLean.pyTruthy) $code = true)
      else `($(mkIdent ``PastaLean.pyTruthy) $code)
    let valuesCodes ← match valuesJson with
      | .arr arr => arr.mapM lowerOperand
      | _ => throwError s!"BoolOp node 'values' field is not an array: {valuesJson}"
    let l := valuesCodes.toList.length
    if l = 0 then throwError s!"BoolOp node 'values' array is empty: {valuesJson}"
    unless op == "and" || op == "or" do throwError s!"Unsupported boolean operator: {op}"
    if !opProp || valuesCodes.any (syntaxHasLift ·.raw) then boolConnective op valuesCodes
    else if op == "and" then valuesCodes.foldlM (fun a b => `($a ∧ $b)) (valuesCodes[0]!) (start := 1)
    else valuesCodes.foldlM (fun a b => `($a ∨ $b)) (valuesCodes[0]!) (start := 1)
  -- A BoolOp as a STATEMENT is a short-circuit side effect: `g and effect` runs `effect` (a mutating
  -- call like `u != v and uf.union(u, v)`) when the guards hold; `g or effect` runs it when they do
  -- not. The last operand is the effect (lowered as a statement); the earlier ones are the guard.
  | `doElem, json => do
    let .ok op := json.getObjValAs? String "op" | throwError s!"BoolOp node missing 'op': {json}"
    let values := (json.getObjValAs? (Array Json) "values").toOption.getD #[]
    if values.size < 2 then
      throwError s!"BoolOp statement needs at least two operands: {json}"
    let effectJson := values[values.size - 1]!
    let guards := values.extract 0 (values.size - 1)
    let guardTerms ← guards.mapM (fun v => do
      let c ← getCode v `term
      let t : TSyntax `term ← if conditionIsBoolean v then pure c else `($(mkIdent ``PastaLean.pyTruthy) $c)
      match op with
      | "or" => `(! $t)
      | _ => pure t)
    let guard ← guardTerms.foldlM (fun a b => `($a && $b)) guardTerms[0]! (start := 1)
    let effects : Array (TSyntax `doElem) := #[← getCode effectJson `doElem]
    `(doElem| if $guard then $[$effects:doElem]*)
  | _, _ => throwError s!"Unsupported syntax category for BoolOp node"

end PastaLean
