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

def index (a i : Item) : M Item := do
  let .num k := i | throw (.Raise "TypeError" "expected integer index")
  let xs ← items a
  let n := if k < 0 then k + (xs.length : Int) else k
  if n < 0 then throw (.Raise "IndexError" "list index out of range")
  let some x := xs[n.toNat]? | throw (.Raise "IndexError" "list index out of range")
  pure x

def times (a count : Item) : M Item := do
  let .num n := count | throw (.Raise "TypeError" "expected integer count")
  let xs ← items a
  fresh (List.replicate n.toNat xs).flatten

def same (a b : Item) : M Item := do
  let r ← asRef a
  let s ← asRef b
  pure (.flag (r.addr == s.addr))

def equalNums (a b : Item) : M Bool := do
  let .num i := a | throw (.Raise "TypeError" "expected integer comparison")
  let .num j := b | throw (.Raise "TypeError" "expected integer comparison")
  pure (i == j)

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
