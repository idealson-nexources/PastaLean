/-!
# What a split function asks of the interpreter that it runs in

The program of `src/split.py` for a function of which one part is translated and another is left to an
interpreter. It imports nothing: an interpreter gives a `Runtime` for its own monad and objects.
`PyVerify/Strict/Split.lean` says what the operations mean, and proves the split.
-/
set_option autoImplicit false

namespace PastaLean.Split

/-- A type of argument of a pure region. -/
inductive Kind | int | ints
  deriving Repr, DecidableEq, Inhabited

inductive Op | add | sub | mul
  deriving Repr, DecidableEq, Inhabited

inductive Rel | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

/-- What a pure region takes from the interpreter. -/
inductive Given | int (n : Int) | ints (xs : Array Int)
  deriving Inhabited

/-- The argument `i` of a pure region. -/
def intAt (gs : List Given) (i : Nat) : Int := match gs[i]? with | some (.int n) => n | _ => 0
def intsAt (gs : List Given) (i : Nat) : Array Int := match gs[i]? with | some (.ints xs) => xs | _ => #[]

/-- The operations that a split function asks for, in a monad `m` on the objects `V`. The names are those of the
globals and builtins that the source reads. -/
structure Runtime (m : Type → Type) (V : Type) where
  int : Int → V
  bool : Bool → V
  pair : V → V → V
  /-- `None`. -/
  unit : V
  /-- Nobody traces, profiles or monitors. -/
  quiet : m Bool
  /-- The name gives what the module that was translated says: its function, with the code that its text has, or the
  builtin of that name. -/
  still : String → m Bool
  /-- An exact integer, or the content of an exact list that holds only these. Runs no Python code. -/
  given : V → m (Option Given)
  /-- The whole function by the interpreter. -/
  whole : List V → m V
  /-- `f(…)`, by the interpreter. -/
  call : String → List V → m V
  /-- `o.name`, by the interpreter. -/
  attr : V → String → m V
  /-- `d["k"]`. -/
  item : V → String → m V
  /-- `len(v)`, whatever the name `len` gives. -/
  len : V → m V
  /-- `l.append(v)`, its result dropped. -/
  append : V → V → m Unit
  /-- `a is b`. -/
  same : V → V → m Bool
  bin : Op → V → V → m V
  /-- The truth of `a < b`. -/
  rel : Rel → V → V → m Bool

section
variable {m : Type → Type} [Monad m] {V : Type}

def Runtime.stills (rt : Runtime m V) : List String → m Bool
  | [] => pure true
  | n :: rest => do if ← rt.still n then rt.stills rest else pure false

def Given.fits : Kind → Given → Bool | .int, .int _ | .ints, .ints _ => true | _, _ => false

def Runtime.givens (rt : Runtime m V) : List Kind → List V → m (Option (List Given))
  | [], [] => pure (some [])
  | t :: ts, v :: vs => do
    match ← rt.given v with
    | some g => if g.fits t then return (← rt.givens ts vs).map (g :: ·) else return none
    | none => return none
  | _, _ => pure none

/-- A pure region: `code` in place of `f(args)`, if nobody traces, the names still give what they gave, and the
arguments are what `types` says; else the interpreter makes the call. Looked at where the region begins, so that
what an interpreted region has done before, to the lists or to the name `f`, is seen. -/
def Runtime.region (rt : Runtime m V) (f : String) (uses : List String) (types : List Kind) (code : List Given → Int)
    (args : List V) : m V := do
  if ← rt.quiet then
    if ← rt.stills (f :: uses) then
      match ← rt.givens types args with
      | some gs => return rt.int (code gs)
      | none => rt.call f args
    else rt.call f args
  else rt.call f args
end

end PastaLean.Split
