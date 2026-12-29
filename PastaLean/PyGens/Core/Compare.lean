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

end PastaLean
