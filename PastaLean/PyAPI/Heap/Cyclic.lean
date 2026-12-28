import PastaLean.PyAPI.Heap.Monad

/-! Dynamic list edges for cyclic programs. Only handles occur inside a
list, so a reference to the containing cell needs no recursive Lean type. -/
namespace PastaLean.Cyclic
set_option autoImplicit false

inductive Item where
  | num (n : Int)
  | flag (b : Bool)
  | link (p : Nat)
  deriving Repr, DecidableEq

abbrev Cell := List Item
abbrev M := HeapM Cell

instance : Storable Cell Cell where
  inject := id
  project := some
  project_inject _ := rfl

def fresh (xs : Cell) : M Item := do
  let r ← alloc xs
  pure (.link r.addr)

def asRef : Item → M (Ref Cell)
  | .link p => pure ⟨p⟩
  | _ => throw (.Raise "TypeError" "expected list")

def items (a : Item) : M Cell := do readRef (← asRef a)

def size (a : Item) : M Item := do pure (.num (← items a).length)

def push (a x : Item) : M Unit := do
  modifyRef (← asRef a) fun xs => xs ++ [x]

def clearList (a : Item) : M Unit := do
  modifyRef (← asRef a) fun _ => []

/-- The integer that an item is: a `bool` is one. -/
def Item.int? : Item → Option Int
  | .num n => some n
  | .flag b => some (if b then 1 else 0)
  | .link _ => none

def index (a i : Item) : M Item := do
  let some k := i.int? | throw (.Raise "TypeError" "expected integer index")
  let xs ← items a
  let n := if k < 0 then k + (xs.length : Int) else k
  if n < 0 then throw (.Raise "IndexError" "list index out of range")
  let some x := xs[n.toNat]? | throw (.Raise "IndexError" "list index out of range")
  pure x

/-- `a * b`: a product, or a repetition with the list on either side. -/
def times (a b : Item) : M Item := do
  match a, b with
  | .link _, .link _ => throw (.Raise "TypeError" "can't multiply sequence by non-int of type 'list'")
  | .link p, n | n, .link p =>
    let xs ← readRef (⟨p⟩ : Ref Cell)
    fresh (List.replicate (n.int?.getD 0).toNat xs).flatten
  | a, b => pure (.num (a.int?.getD 0 * b.int?.getD 0))

/-- `a is b`. Which integers are one object is a choice of the implementation: not answered. -/
def same (a b : Item) : M Item := do
  match a, b with
  | .link p, .link q => pure (.flag (p == q))
  | .flag x, .flag y => pure (.flag (x == y))
  | .num _, .num _ => throw (.Raise "Unsupported" "cyclic backend: identity of integers")
  | _, _ => pure (.flag false)

/-- `a == b`. The front end admits it only as the test of a conditional expression. Lists are not
compared: `Unsupported` is no exception of Python, and nothing that Python would do is claimed. -/
def equalNums (a b : Item) : M Bool := do
  match a.int?, b.int? with
  | some i, some j => pure (i == j)
  | none, none => throw (.Raise "Unsupported" "cyclic backend: comparison of lists")
  | _, _ => pure false

/-- Follow the current ancestor chain, not a global visited set. Repeated
siblings serialize twice. At most H.next distinct live cells can be ancestors. -/
def render (H : Heap Cell) (anc : List Nat) (fuel : Nat) (a : Item) :
    Except PyException String := do
  match a with
  | .num i => pure (toString i)
  | .flag b => pure (if b then "true" else "false")
  | .link p =>
    let some xs := H.store p | throw (.Raise "ReferenceError" "missing list")
    if p ∈ anc then throw (.Raise "ValueError" "Circular reference detected")
    match fuel with
    | 0 => throw (.Raise "ReferenceError" "invalid heap frontier")
    | n+1 =>
      let parts ← xs.mapM (render H (p::anc) n)
      pure ("[" ++ String.intercalate ", " parts ++ "]")

def snapshot (a : Item) : M String :=
  show HeapBase Cell String from do
    let H ← get
    match render H [] H.next a with
    | .ok line => pure line
    | .error e => throw e

def execute (program : M (Array String)) : IO Unit := do
  match (run program).1 with
  | .ok lines => for line in lines do IO.println line
  | .error e => throw (IO.userError (toString e))

end PastaLean.Cyclic
