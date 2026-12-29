import PastaLean.PyAPI.Heap.Monad
import PastaLean.PyAPI.CommonProtocols.ItemError

/-!
# Heap runtime — items of a container held by reference

`xs[i]`, `xs[i] = v`, `del xs[i]` and `xs.pop(i)` on a `Ref`: the content is read once, after the arguments,
and an item that is not there raises Python's `IndexError` or `KeyError` with the heap unchanged.
-/

namespace PastaLean

variable {V α ι β : Type}

/-- The content of `r`, once `use` of the item `i` is known not to fail. -/
def readItemRef [Storable V α] [PyItemError α ι] (use : ItemUse) (r : Ref α) (i : ι) : HeapM V α := do
  let c ← readRef r
  match pyItemError? use c i with
  | some e => throw e
  | none => pure c

def getItemRef [Storable V α] [PyGetItem α ι β] [PyItemError α ι] (r : Ref α) (i : ι) : HeapM V β := do
  return pyGetItem (← readItemRef .get r i) i

def setItemRef [Storable V α] [PySetItem α ι β] [PyItemError α ι] (r : Ref α) (i : ι) (v : β) :
    HeapM V Unit := do
  writeRef r (pySetItem (← readItemRef .set r i) i v)

def delItemRef [Storable V α] [PyDelItem α ι] [PyItemError α ι] (r : Ref α) (i : ι) : HeapM V Unit := do
  writeRef r (pyDelItem (← readItemRef .del r i) i)

/-- `r.pop(i)`: the item, taken out of the container. -/
def popItemRef [Storable V α] [PyGetItem α ι β] [PyDelItem α ι] [PyItemError α ι] (r : Ref α) (i : ι) :
    HeapM V β := do
  let c ← readItemRef .pop r i
  writeRef r (pyDelItem c i)
  return pyGetItem c i

/-- `r[i]` in any heap monad `m`. -/
def getItemM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m]
    [PyGetItem α ι β] [PyItemError α ι] (r : Ref α) (i : ι) : m β :=
  liftM (getItemRef (V := V) r i)

/-- `r[i] = v` in any heap monad `m`. -/
def setItemM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m]
    [PySetItem α ι β] [PyItemError α ι] (r : Ref α) (i : ι) (v : β) : m Unit :=
  liftM (setItemRef (V := V) r i v)

/-- `del r[i]` in any heap monad `m`. -/
def delItemM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m]
    [PyDelItem α ι] [PyItemError α ι] (r : Ref α) (i : ι) : m Unit :=
  liftM (delItemRef (V := V) r i)

/-- `r.pop(i)` in any heap monad `m`. -/
def popItemM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m]
    [PyGetItem α ι β] [PyDelItem α ι] [PyItemError α ι] (r : Ref α) (i : ι) : m β :=
  liftM (popItemRef (V := V) r i)

/-! ## A loop over a container that its body may change -/

/-- The item that a loop comes to at its turn `i`, read then: Python does not copy what it goes through.
`start` is the size before the first turn. -/
class PyIterStep (α : Type) (β : outParam Type) where
  size : α → Nat
  step : α → Nat → Nat → Except PyException (Option β)

instance : PyIterStep (List β) β := ⟨List.length, fun xs _ i => .ok xs[i]?⟩

def iterSizeRef [Storable V α] [PyIterStep α β] (r : Ref α) : HeapM V Nat := do
  return PyIterStep.size (← readRef r)

def iterStepRef [Storable V α] [PyIterStep α β] (r : Ref α) (start i : Nat) : HeapM V (Option β) := do
  match PyIterStep.step (← readRef r) start i with
  | .ok x => pure x
  | .error e => throw e

def iterSizeM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m] [PyIterStep α β]
    (r : Ref α) : m Nat :=
  liftM (iterSizeRef (V := V) r)

def iterStepM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m] [PyIterStep α β]
    (r : Ref α) (start i : Nat) : m (Option β) :=
  liftM (iterStepRef (V := V) r start i)

/-- `reversed(xs)`: from the last item of the list as it was before the first turn. -/
def iterBackM {m : Type → Type} [IsHeapMonad m V] [Monad m] [Storable V (List α)] [MonadLiftT (HeapM V) m]
    (r : Ref (List α)) (start i : Nat) : m (Option α) := do
  let xs : List α ← liftM (readRef (V := V) r)
  return if i < start then xs[start - 1 - i]? else none

def iterMapM {m : Type → Type} [Monad m] (f : α → β) (step : m (Option α)) : m (Option β) := do
  return (← step).map f

/-- `zip`: when the first has no item left, the second is not asked. -/
def iterZipM {m : Type → Type} [Monad m] (a : m (Option α)) (b : m (Option β)) : m (Option (α × β)) := do
  match ← a with
  | none => pure none
  | some x => iterMapM (x, ·) b

/-! ## `==` of two containers held by reference -/

/-- Values without a `Ref` inside, whose `==` is Python's: a `Ref` compares by address, which is `is`. -/
class PyNoRef (α : Type)
instance : PyNoRef Int := ⟨⟩
instance : PyNoRef Bool := ⟨⟩
instance : PyNoRef String := ⟨⟩
instance : PyNoRef Rat := ⟨⟩
instance : PyNoRef Float := ⟨⟩
instance {α : Type} [PyNoRef α] : PyNoRef (List α) := ⟨⟩
instance {α : Type} [PyNoRef α] : PyNoRef (Option α) := ⟨⟩
instance {α β : Type} [PyNoRef α] [PyNoRef β] : PyNoRef (α × β) := ⟨⟩

def pySameContent {α : Type} [PyNoRef α] [BEq α] (a b : α) : Bool := a == b

end PastaLean
