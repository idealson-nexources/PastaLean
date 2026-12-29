import Libraries.functools.FunctoolsDef
import PastaLean.PyAPI.Heap.Checked

/-! # `functools` — the operations that raise, as in `PastaLean/PyAPI/Heap/Checked.lean` -/

namespace Libraries.functools

open PastaLean

def pyReduceM {α β : Type} {m : Type → Type} [Monad m] [MonadExceptOf PyException m] [PyIterable α β] [Inhabited β]
    (xs : α) (f : β → β → β) (init : Option β := none) : m β := do
  orRaiseM (if init.isNone && (pyIter xs).isEmpty then
    some (.Raise "TypeError" "reduce() of empty iterable with no initial value") else none) ()
  return pyReduce xs f init

end Libraries.functools
