import Lean

/-!
# Is the text that is emitted read as the term that was made?

The generator makes a term, and Lean's printer writes it. The printer does not see that a line can be read as what follows the line before: `let x := v`,
then `-n`, is `v - n` (`guardMinus`). With `PASTALEAN_READ_AGAIN` in the environment each text is read again and compared; `tests/test_read_again.py`.
-/
set_option autoImplicit false

namespace PastaLean
open Lean

/-- What is compared of a term: no place, no parenthesis, no mark of hygiene; a name as it is written. -/
partial def bareSyntax : Syntax → Syntax
  | .atom _ a => .atom .none <| match a.trimAscii.toString with
    | "<=" => "≤" | ">=" => "≥" | "=>" => "↦" | "->" => "→" | "<-" => "←" | "λ" => "fun" | "!=" => "!=" | a => a
  | .ident _ _ n _ => .ident .none "".toRawSubstring (n.eraseMacroScopes.toString.toName) []
  | .missing => .missing
  | .node _ k args =>
    if k == ``Lean.Parser.Term.paren then bareSyntax args[1]!
    else if k == ``Lean.Parser.Term.doExpr || k == ``Lean.Parser.Term.app && args[1]!.getNumArgs == 0 then bareSyntax args[0]!
    else if k == ``Lean.Parser.Term.hole then .ident .none "".toRawSubstring `_ []
    else if k == ``Lean.Parser.Term.doNested then .node .none ``Lean.Parser.Term.do (args.map bareSyntax)
    else if k == ``Lean.Parser.Term.proj then
      match bareSyntax args[0]!, bareSyntax args[2]! with
      | .ident _ _ a _, .ident _ _ b _ => .ident .none "".toRawSubstring (a ++ b) []
      -- `(f x).a.b`: Lean reads one name, `a.b`.
      | .node _ ``Lean.Parser.Term.proj #[x, dot, .ident _ _ a _], .ident _ _ b _ => .node .none k #[x, dot, .ident .none "".toRawSubstring (a ++ b) []]
      | a, b => .node .none k #[a, .atom .none ".", b]
    else
      let args := (args.filter fun a => !a.isOfKind hygieneInfoKind).map bareSyntax
      .node .none k args

/-- `_`, alone. -/
partial def isUnder : Syntax → Bool
  | .ident _ _ n _ => n == `_
  | .node _ _ #[a] => isUnder a
  | _ => false

/-- The first place where two terms differ. -/
partial def differs : Syntax → Syntax → Option String
  | .atom _ a, .atom _ b => if a == b then none else some s!"atom {a} / {b}"
  | .ident _ _ a _, .ident _ _ b _ => if a == b then none else some s!"name {a} / {b}"
  | .missing, .missing => none
  | a, .node i `choice bs => if (bs.any fun b => (differs a b).isNone) then none else differs a (bs[0]?.getD (.node i `none #[]))
  | .node _ `choice as, b => if (as.any fun a => (differs a b).isNone) then none else differs (as[0]?.getD .missing) b
  | .node _ k as, .node _ l bs =>
    if k == ``Lean.Parser.Term.letIdDeclNoBinders && l == ``Lean.Parser.Term.letPatDecl && isUnder as[0]! && isUnder bs[0]! then
      -- `let _ := v` is read as a pattern.
      differs as[as.size - 1]! bs[bs.size - 1]!
    else if k != l then some s!"{k} / {l}"
    else if as.size != bs.size then some s!"{k}: {as.size} / {bs.size}"
    else (as.zip bs).findSome? fun (a, b) => differs a b
  | a, b => some s!"{a.getKind} / {b.getKind}"

/-- Lean reads the text again: is it the term that was written? -/
def readAgain (kind : Name) (code : Syntax) (fmt : Format) : CoreM Unit := do
  let text := fmt.pretty.replace "✝" ""
  let mut env ← getEnv
  for n in [`PastaLean, `Std.Do, `Lean.Order, `BigOperators] do env := Parser.parserExtension.activateScoped env n
  match Parser.runParserCategory env kind text with
  | .error e => throwError "read again: not read: {e}\n{text}"
  | .ok made => if let some d := differs (bareSyntax code) (bareSyntax made) then throwError "read again: {d}\n{text}"

/-- Is each text to be read again? -/
def readsAgain : IO Bool := return (← IO.getEnv "PASTALEAN_READ_AGAIN").isSome

end PastaLean
