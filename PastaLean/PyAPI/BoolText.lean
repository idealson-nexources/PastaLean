/-! `s!"{b}"` for a `bool`, in the programs that are written: their namespace is in this one. -/

namespace PastaLean

scoped instance (priority := high) pyBoolToString : ToString Bool := ⟨fun b => if b then "True" else "False"⟩

end PastaLean
