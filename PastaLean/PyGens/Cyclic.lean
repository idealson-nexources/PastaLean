import Lean.Data.Json

/-! Whole-program lowering for the opt-in cyclic-list IR. The source front
end validates scope and arity. Only checked identifiers and integers from
the input may be spliced into the generated text. -/
namespace PastaLean.CyclicGen
open Lean
abbrev Result := Except String

private def ident (j : Json) : Result String := do
  let s ← j.getStr?
  unless !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_') do
    throw "invalid cyclic identifier"
  pure s

private def name (j : Json) : Result String := do ident (← j.getObjVal? "name")
private def tag (j : Json) : Result String := j.getObjValAs? String "op"
private def nodes (j : Json) (field : String) : Result (List Json) := do
  pure (← (← j.getObjVal? field).getArr?).toList

private partial def expr (j : Json) : Result String := do
  let op ← tag j
  let args ← (← nodes j "args").mapM expr
  match op, args with
  | "var", [] => pure ("v_" ++ (← name j))
  | "int", [] => pure ("(Item.num (" ++ toString (← j.getObjValAs? Int "value") ++ "))")
  | "list", xs => pure ("(← fresh [" ++ String.intercalate ", " xs ++ "])")
  | "call", xs => pure ("(← fn_" ++ (← name j) ++ " " ++ String.intercalate " " xs ++ ")")
  | "pick", [test,yes,no] =>
    pure ("(← if " ++ test ++ " then (do pure " ++ yes ++ ") else (do pure " ++ no ++ "))")
  | "len", [x] => pure ("(← size " ++ x ++ ")")
  | _, [a,b] =>
    let f ← match op with
      | "index" => pure "index"
      | "is" => pure "same"
      | "times" => pure "times"
      | "eq" => pure "equalNums"
      | _ => throw ("unsupported binary op " ++ op)
    pure ("(← " ++ f ++ " " ++ a ++ " " ++ b ++ ")")
  | _, _ => throw ("unsupported cyclic expression " ++ op)

private partial def block (body : List Json) (indent : String) : Result String := do
  let mut out := ""
  for j in body do
    let args ← (← nodes j "args").mapM expr
    let line ← match ← tag j, args with
      | "let", [x] => pure ("let mut v_" ++ (← name j) ++ " : Item := " ++ x)
      | "set", [x] => pure ("v_" ++ (← name j) ++ " := " ++ x)
      | "push", [a,x] => pure ("push " ++ a ++ " " ++ x)
      | "clear", [a] => pure ("clearList " ++ a)
      | "emit", [x] => pure ("output := output.push (← snapshot " ++ x ++ ")")
      | "return", [x] => pure ("return " ++ x)
      | "loop", [xs] => do
        let inner ← block (← nodes j "body") (indent ++ "  ")
        pure ("for v_" ++ (← name j) ++ " in (← items " ++ xs ++ ") do\n" ++ inner)
      | op, _ => throw ("unsupported cyclic statement " ++ op)
    out := out ++ indent ++ line ++ "\n"
  return out

def generate (ir : Json) : Result String := do
  unless (← ir.getObjValAs? Nat "schema") == 1 do throw "unknown cyclic schema"
  let mut out := "import PastaLean.PyAPI.Heap.Cyclic\n\nnamespace PastaLean.User.Root\nopen PastaLean.Cyclic\nset_option linter.unusedVariables false\n"
  for fn in ← nodes ir "functions" do
    out := out ++ "\ndef fn_" ++ (← name fn)
    for arg in ← nodes fn "params" do
      out := out ++ " (v_" ++ (← ident arg) ++ " : Item)"
    out := out ++ " : M Item := do\n" ++ (← block (← nodes fn "body") "  ")
  out := out ++ "\ndef program : M (Array String) := do\n  let mut output : Array String := #[]\n"
  out := out ++ (← block (← nodes ir "body") "  ")
  return out ++ "  return output\n\ndef main : IO Unit := execute program\nend PastaLean.User.Root\n"

end PastaLean.CyclicGen
