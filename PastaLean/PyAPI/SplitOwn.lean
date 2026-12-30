import PastaLean.PyAPI.Split
import PastaLean.PyAPI.Heap

/-!
# A translated function that appends, away from the objects of the interpreter

The emitted definition of a function with one list runs on a heap of its own that holds the content of that list. What
it has appended there is given back, for the interpreter to append to its own list (`Runtime.writes`).
-/
set_option autoImplicit false

namespace PastaLean.Split

/-- The one kind of cell of such a heap. -/
structure Own where
  ints : List Int

instance : Storable Own (List Int) := ⟨Own.mk, fun v => some v.ints, fun _ => rfl⟩

def ownHeap (xs : List Int) : Heap Own :=
  ⟨fun a => if a = 0 then some ⟨xs⟩ else none, 1, fun a h => by simp; omega⟩

/-- The result, and the integers appended to `xs`, in order. An exception is excluded by the rule. -/
def appended (f : Ref (List Int) → HeapM Own Int) (xs : Array Int) : Int × List Int :=
  match runFrom (f ⟨0⟩) (ownHeap xs.toList) with
  | (.ok n, K) => (n, ((K.store 0).map (·.ints.drop xs.size)).getD [])
  | (.error _, _) => (0, [])

end PastaLean.Split
