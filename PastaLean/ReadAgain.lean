import Lean

/-!
# Is the text that is emitted read as the term that was made?

The generator makes a term, and Lean's printer writes it. The printer does not see that a line can be read as what follows the line before: `let x := v`,
then `-n`, is `v - n` (`guardMinus`). With `PASTALEAN_READ_AGAIN` in the environment each text is read again and compared; `tests/test_read_again.py`.
-/
set_option autoImplicit false

namespace PastaLean
open Lean

/-- Is there a `return` of this `do`, and not of one in it? -/
partial def returns : Syntax → Bool
  | .node _ k args => k == ``Lean.Parser.Term.doReturn || k != ``Lean.Parser.Term.do && args.any returns
  | _ => false

/-- What is in the parentheses. -/
partial def inner (s : Syntax) : Syntax := if s.isOfKind ``Lean.Parser.Term.paren then inner s[1] else s

/-- What is compared of a term: no place, no parenthesis, no mark of hygiene (`captured`); a name as it is written. -/
partial def bareSyntax : Syntax → Syntax
  | .atom _ a => .atom .none <| match a.trimAscii.toString with
    | "<=" => "≤" | ">=" => "≥" | "=>" => "↦" | "->" => "→" | "<-" => "←" | "λ" => "fun" | "!=" => "!=" | a => a
  | .ident _ _ n _ => .ident .none "".toRawSubstring (n.eraseMacroScopes.toString.toName) []
  | .missing => .missing
  | .node _ k args =>
    if k == ``Lean.Parser.Term.paren then bareSyntax args[1]!
    else if k == ``Lean.Parser.Term.doExpr then
      -- A `return` in a `do` that is a value leaves that value; in one that is a statement, the function.
      let a := bareSyntax args[0]!
      if a.isOfKind ``Lean.Parser.Term.do && (inner args[0]!).getArgs.any returns then .node .none k #[a] else a
    else if k == ``Lean.Parser.Term.app && args[1]!.getNumArgs == 0 then bareSyntax args[0]!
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

/-- The names of a term that are variables, with their scopes. -/
partial def variables : Syntax → Array Name
  | .ident _ _ n found => if found.isEmpty then #[n] else #[]
  | .node _ k args => if k == ``Lean.Parser.Term.proj then variables args[0]! else args.flatMap variables
  | _ => #[]

/-- The names of a binder or of a pattern: not those of its type, nor a constructor. -/
partial def named : Syntax → Array Name
  | .ident _ _ n found => if found.isEmpty then #[n] else #[]
  | .node _ k args =>
    if k == ``Lean.Parser.Term.typeAscription || k == ``Lean.Parser.Term.app || k == ``Lean.Parser.Term.explicitBinder
      || k == ``Lean.Parser.Term.implicitBinder then named args[1]!
    else if k == ``Lean.Parser.Term.instBinder then #[]
    else args.flatMap named
  | _ => #[]

/-- The names that a term binds. -/
partial def binders : Syntax → Array Name
  | .node _ k args =>
    let here := if k == ``Lean.Parser.Term.basicFun || k == ``Lean.Parser.Term.doIdDecl || k == ``Lean.Parser.Term.doPatDecl
        || k == ``Lean.Parser.Term.letPatDecl then named args[0]!
      else if k == ``Lean.Parser.Term.letIdDecl || k == ``Lean.Parser.Term.letIdDeclNoBinders then named args[0]! ++ (args[1]?.map named).getD #[]
      else if k == ``Lean.Parser.Term.matchAlt || k == ``Lean.Parser.Term.explicitBinder || k == ``Lean.Parser.Term.implicitBinder
        || k == ``Lean.Parser.Term.doForDecl then named args[1]!
      else #[]
    here ++ args.flatMap binders
  | _ => #[]

/-- A constant of the generator, as `true`, where the program binds this name: the text would mean the variable. It is written from the root. -/
def guardNames (code : Syntax) : CoreM Syntax := do
  let own := ((binders code).filter (!·.hasMacroScopes)).toList.eraseDups
  if own.isEmpty then return code
  code.replaceM fun
    | .ident i _ n found => return do
      let .decl d fields ← found.find? (· matches .decl ..) | none
      if own.contains n.eraseMacroScopes.getRoot then some (mkIdentFrom (.ident i default n found) (fields.foldl Name.str (`_root_ ++ d))) else none
    | _ => return none

/-- The constants of a term that the generator means, as they are written. -/
partial def constants : Syntax → Array Name
  | .ident _ _ n found => if found.any (· matches .decl ..) then #[n.eraseMacroScopes] else #[]
  | .node _ _ args => args.flatMap constants
  | _ => #[]

/-- Where a binder is read with what it binds. -/
def scopes : List Name :=
  [``Lean.Parser.Term.fun, ``Lean.Parser.Term.let, ``Lean.Parser.Term.have, ``Lean.Parser.Term.matchAlt, ``Lean.Parser.Term.doSeqIndent,
   ``Lean.Parser.Term.doSeqBracketed, ``Lean.Parser.Term.doFor]

/-- A name with a scope that is written as another one in the smallest of `scopes` that has it wherever it stands: the text may read the one for the other. -/
partial def captured (code : Syntax) : Option Name :=
  let all := variables code
  let own := ((binders code).filter (!·.hasMacroScopes)).toList.eraseDups
  (constants code).find? (own.contains ·.getRoot) <|> (all.toList.eraseDups.filter (·.hasMacroScopes)).find? fun n =>
    let same := fun m : Name => m != n && m.eraseMacroScopes == n.eraseMacroScopes
    -- Of `main`: a `result` of the program is in the value that is given to this one, and not after it.
    !(n.eraseMacroScopes == `result && all.contains `main) && (variables (within n (all.count n) code code)).any same
where
  within (n : Name) (size : Nat) (last now : Syntax) : Syntax :=
    let last := if scopes.contains now.getKind then now else last
    match now.getArgs.find? fun a => (variables a).count n == size with
    | some a => within n size last a
    | none => last

/-- Lean reads the text again: is it the term that was written? -/
def readAgain (kind : Name) (code : Syntax) (fmt : Format) : CoreM Unit := do
  let text := fmt.pretty.replace "✝" ""
  if let some n := captured code then throwError "read again: two names are written {n.eraseMacroScopes}\n{text}"
  let mut env ← getEnv
  for n in [`PastaLean, `Std.Do, `Lean.Order, `BigOperators] do env := Parser.parserExtension.activateScoped env n
  match Parser.runParserCategory env kind text with
  | .error e => throwError "read again: not read: {e}\n{text}"
  | .ok made => if let some d := differs (bareSyntax code) (bareSyntax made) then throwError "read again: {d}\n{text}"

/-- Is each text to be read again? -/
def readsAgain : IO Bool := return (← IO.getEnv "PASTALEAN_READ_AGAIN").isSome

end PastaLean
