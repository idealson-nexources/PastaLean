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

/-- An expression on integers. `leaf i` is its part `i`, in the order in which Python evaluates them. -/
inductive Calc | leaf (i : Nat) | lit (n : Int) | bin (o : Op) (a b : Calc)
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
  /-- What a global or builtin name gives now. Python looks it up before it evaluates the arguments of the call. -/
  load : String → m V
  /-- The object is what the module that was translated says of the name: its function, with the code that its text has,
  or the builtin of that name. Runs no Python code. -/
  kept : String → V → m Bool
  /-- The name gives such an object now. Runs no Python code, and does not raise. -/
  still : String → m Bool
  /-- An exact integer, or the content of an exact list that holds only these. Runs no Python code. -/
  given : V → m (Option Given)
  /-- `frame args body`: opens the frame of the function with its arguments, runs the body, and ends the frame, by the
  result or by an exception. The frame holds the locals as long as Python does, when nothing reads them any more too: the
  end of an object may run code. The body gets the frame, to give it to `put`. -/
  frame : List V → (V → m V) → m V
  /-- `put fr i v`: from here on the local `i` of the frame is `v`, and what it was before is let go. The parameters come
  first, then the other locals in the order in which they are first bound, as in `co_varnames`. -/
  put : V → Nat → V → m Unit
  /-- The whole function by the interpreter. -/
  whole : List V → m V
  /-- `f(…)`, for the object `f`, by the interpreter. -/
  call : V → List V → m V
  /-- `o.name`, by the interpreter. -/
  attr : V → String → m V
  /-- `d["k"]`. -/
  item : V → String → m V
  /-- `d[k]`, by the interpreter: it may run the code of `d` and of `k`. -/
  get : V → V → m V
  /-- `l.append(v)`, its result dropped. -/
  append : V → V → m Unit
  /-- `a is b`. -/
  same : V → V → m Bool
  bin : Op → V → V → m V
  /-- The truth of `a < b`. -/
  rel : Rel → V → V → m Bool
  /-- The region of this name, that replaces no call, has run, or was left to the interpreter. Does nothing: it is for who
  watches. -/
  note : String → Bool → m Unit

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

/-- A pure region: `code` in place of `f(args)`, if nobody traces, the object `f` is the function that `name` was, the
names that it reads give what they gave, and the arguments are what `types` says; else the interpreter calls `f`.
Looked at where the call begins, when `f` and the arguments are there, so that what Python code has done before, to the
lists or to the names, is seen. -/
def Runtime.region (rt : Runtime m V) (f : V) (name : String) (uses : List String) (types : List Kind)
    (code : List Given → Int) (args : List V) : m V := do
  if ← rt.quiet then
    if ← rt.kept name f then
      if ← rt.stills uses then
        match ← rt.givens types args with
        | some gs => return rt.int (code gs)
        | none => rt.call f args
      else rt.call f args
    else rt.call f args
  else rt.call f args

/-- The argument that is a list, for a function that has one. -/
def target {V : Type} : List Kind → List V → Option V
  | .ints :: _, v :: _ => some v
  | .int :: ts, _ :: vs => target ts vs
  | _, _ => none

def Runtime.extend (rt : Runtime m V) (l : V) : List Int → m Unit
  | [] => pure ()
  | n :: rest => do
    rt.append l (rt.int n)
    rt.extend l rest

/-- The same for a function that appends to its one list: `code` gives the result, and what is appended. No code of the
interpreter runs from the questions to the last `append`: `givens` has said that the list is exact. -/
def Runtime.writes (rt : Runtime m V) (f : V) (name : String) (uses : List String) (types : List Kind)
    (code : List Given → Int × List Int) (args : List V) : m V := do
  if ← rt.quiet then
    if ← rt.kept name f then
      if ← rt.stills uses then
        match ← rt.givens types args, target types args with
        | some gs, some l => do
          rt.extend l (code gs).2
          return rt.int (code gs).1
        | _, _ => rt.call f args
      else rt.call f args
    else rt.call f args
  else rt.call f args

/-- The expression by the operations of the interpreter. -/
def Calc.plain (rt : Runtime m V) (leaves : List (m V)) : Calc → m V
  | .leaf i => leaves[i]?.getD (pure rt.unit)
  | .lit n => pure (rt.int n)
  | .bin o a b => do rt.bin o (← a.plain rt leaves) (← b.plain rt leaves)

/-- A region that is an expression: `code` of its parts, evaluated in their order. `done` are those that are there. At the
first that is not an exact integer the interpreter goes on, from that very place: what is before it was only arithmetic
on exact integers, so to do it now is to have done it then. -/
def Runtime.arith (rt : Runtime m V) (name : String) (t : Calc) (code : (Nat → Int) → Int) (done : List Int) : List (m V) → m V
  | [] => do
    rt.note name true
    return rt.int (code fun i => done[i]?.getD 0)
  | leaf :: rest => do
    let v ← leaf
    match ← rt.given v with
    | some (.int n) => rt.arith name t code (done ++ [n]) rest
    | _ => do
      rt.note name false
      t.plain rt (done.map (fun n => pure (rt.int n)) ++ pure v :: rest)
end

end PastaLean.Split
