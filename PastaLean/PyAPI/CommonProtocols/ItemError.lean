import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.CommonProtocols.GetItem
import PastaLean.PyAPI.CommonProtocols.SetItem

namespace PastaLean

/-- What is done with `container[index]`. -/
inductive ItemUse | get | set | del | pop
  deriving DecidableEq, Repr

/-- The error that Python raises for `container[index]`, `none` when the item is there. The operations
themselves (`pyGetItem`, `pySetItem`, `pyDelItem`) are total; a monadic caller asks this first. A container
without an instance has no monadic item access: the code is refused rather than given a default. -/
class PyItemError (α : Type) (ι : outParam Type) where
  itemError? : ItemUse → α → ι → Option PyException

def pyItemError? {α ι : Type} [PyItemError α ι] (use : ItemUse) (c : α) (i : ι) : Option PyException :=
  PyItemError.itemError? use c i

/-- Python's error for the position `i` in a list of `n` elements. -/
def pyIndexError? (use : ItemUse) (n : Nat) (i : Int) : Option PyException :=
  if -(n : Int) ≤ i ∧ i < n then none
  else some <| match use with
    | .get => pyIndexFault "list index out of range" i
    | .set | .del => pyIndexFault "list assignment index out of range" i
    | .pop => if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then .Raise "IndexError" (if n = 0 then "pop from empty list" else "pop index out of range")
      else .Raise "OverflowError" "Python int too large to convert to C ssize_t"

instance {β : Type} : PyItemError (List β) Int where
  itemError? use xs i := pyIndexError? use xs.length i

instance {β : Type} : PyItemError (Array β) Int where
  itemError? use xs i := pyIndexError? use xs.size i

/-- Assignment inserts; the other uses need the key. Python's message is the `repr` of the key. -/
def pyKeyError? (use : ItemUse) (found : Bool) (key : String) : Option PyException :=
  if found || use = .set then none else some (.Raise "KeyError" key)

instance {κ ν : Type} [BEq κ] [Hashable κ] [PyPrintable κ] : PyItemError (Std.HashMap κ ν) κ where
  itemError? use m k := pyKeyError? use (m.contains k) (pyReprify k)

end PastaLean
