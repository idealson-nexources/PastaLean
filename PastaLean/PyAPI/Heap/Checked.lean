import PastaLean.PyAPI.Core
import PastaLean.PyAPI.Operators
import PastaLean.PyAPI.Builtins.Casting
import PastaLean.PyAPI.Builtins.Math
import PastaLean.PyAPI.PyAny

/-!
# Heap runtime — operations that raise

`%`, `//`, `/`, `**`, `divmod`, `range` and `assert` in a monad with Python's exceptions (`--heap`). The pure
operations are total and give a default where Python raises; these ask first. The message is CPython 3.12's.
-/

namespace PastaLean

/-- A number, as the error of a division needs it. A type without an instance has no checked division. -/
class PyNumKind (α : Type) where
  isZero : α → Bool
  isFloat : α → Bool
  isNeg : α → Bool

instance : PyNumKind Int := ⟨(· == 0), fun _ => false, (· < 0)⟩
instance : PyNumKind Nat := ⟨(· == 0), fun _ => false, fun _ => false⟩
instance : PyNumKind Bool := ⟨(!·), fun _ => false, fun _ => false⟩
instance : PyNumKind Rat := ⟨(· == 0), fun _ => true, (· < 0)⟩
instance : PyNumKind Float := ⟨(· == 0.0), fun _ => true, (· < 0.0)⟩
instance : PyNumKind PyAny where
  isZero | .int n => n == 0 | .bool b => !b | .float q => q == 0 | _ => false
  isFloat | .float _ => true | _ => false
  isNeg | .int n => n < 0 | .float q => q < 0 | _ => false

inductive DivUse | mod | floorDiv | div | divmod
  deriving DecidableEq, Repr

variable {α β γ : Type}

/-- The error of a division of `a` by `b`, `none` when `b` is not zero. -/
def pyDivError? [PyNumKind α] [PyNumKind β] (use : DivUse) (a : α) (b : β) : Option PyException :=
  if !PyNumKind.isZero b then none
  else some <| .Raise "ZeroDivisionError" <|
    match use, PyNumKind.isFloat a || PyNumKind.isFloat b with
    | .mod, false => "integer modulo by zero"
    | .mod, true => "float modulo"
    | .floorDiv, false | .divmod, false => "integer division or modulo by zero"
    | .floorDiv, true => "float floor division by zero"
    | .divmod, true => "float divmod()"
    | .div, false => "division by zero"
    | .div, true => "float division by zero"

/-- `2 ** -1` is a float in Python and has no value of the type of `^ₚ`: `Unsupported` is no exception of
Python, and nothing that Python would do is claimed. -/
def pyPowError? [PyNumKind α] [PyNumKind β] (a : α) (b : β) : Option PyException :=
  if !PyNumKind.isNeg b then none
  else if PyNumKind.isZero a then
    some (.Raise "ZeroDivisionError" "0.0 cannot be raised to a negative power")
  else if PyNumKind.isFloat a || PyNumKind.isFloat b then none
  else some (.Raise "Unsupported" "an integer to a negative power is a float")

/-- From half a step above the largest double on, `float(n)` has no value. -/
def pyFloatIntError? (n : Int) : Option PyException :=
  if n.natAbs < 2 ^ 1024 - 2 ^ 970 then none
  else some (.Raise "OverflowError" "int too large to convert to float")

/-- The error of `a / b` that is not about zero: a number that no float holds. -/
class PyDivOverflow (α β : Type) where
  error? : α → β → Option PyException

instance (priority := low) : PyDivOverflow α β := ⟨fun _ _ => none⟩
instance : PyDivOverflow Int Float := ⟨fun a _ => pyFloatIntError? a⟩
instance : PyDivOverflow Float Int := ⟨fun _ b => pyFloatIntError? b⟩
instance : PyDivOverflow Int Int where
  -- the quotient is no larger than `a`
  error? a b := if b == 0 || (pyFloatIntError? a).isNone || !(ratToFloatRound ((a : ℚ) / b)).isInf then none
    else some (.Raise "OverflowError" "integer division result too large for a float")

section
variable {m : Type → Type} [Monad m] [MonadExceptOf PyException m]

/-- `v`, once there is no error. -/
@[macro_inline]
def orRaiseM (error? : Option PyException) (v : α) : m α :=
  match error? with
  | some e => throw e
  | none => pure v

variable [PyNumKind α] [PyNumKind β]

def pyModM [PyModulo α β γ] (a : α) (b : β) : m γ := do
  orRaiseM (pyDivError? .mod a b) ()
  return a %ₚ b

def pyFloorDivM [PyFloorDiv α β γ] (a : α) (b : β) : m γ := do
  orRaiseM (pyDivError? .floorDiv a b) ()
  return pyFloorDiv a b

def pyDivM [PyHDiv α β γ] (a : α) (b : β) : m γ := do
  orRaiseM (pyDivError? .div a b) ()
  return a /ₚ b

def pyTrueDivM [PyTrueDiv α β] [PyDivOverflow α β] (a : α) (b : β) : m Float := do
  orRaiseM (PyDivOverflow.error? a b) ()
  orRaiseM (pyDivError? .div a b) ()
  return pyTrueDiv a b

/-- The error of `a << b` and `a >> b`. -/
def pyShiftError? (b : β) : Option PyException :=
  if PyNumKind.isNeg b then some (.Raise "ValueError" "negative shift count") else none

def pyShiftLeftM [PyShiftLeft α β γ] (a : α) (b : β) : m γ := do
  orRaiseM (pyShiftError? b) ()
  return pyShiftLeft a b

def pyShiftRightM [PyShiftRight α β γ] (a : α) (b : β) : m γ := do
  orRaiseM (pyShiftError? b) ()
  return pyShiftRight a b

def pyPowM [PyHPow α β γ] (a : α) (b : β) : m γ := do
  orRaiseM (pyPowError? a b) ()
  return a ^ₚ b

end

section
variable {m : Type → Type} [Monad m] [MonadExceptOf PyException m]

def pyDivmodM (a b : Int) : m (Int × Int) := do
  orRaiseM (pyDivError? .divmod a b) ()
  return pyDivmod a b

def pyRangeM (stop : Int) (start : Int := 0) (step : Int := 1) : m (List Int) :=
  orRaiseM (if step == 0 then some (.Raise "ValueError" "range() arg 3 must not be zero") else none)
    (pyRange stop start step)

end

end PastaLean
