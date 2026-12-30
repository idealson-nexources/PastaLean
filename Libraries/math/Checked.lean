import Libraries.math.MathDef
import PastaLean.PyAPI.Heap.CheckedCalls

/-!
# `math` — the operations that raise

As in `PastaLean/PyAPI/Heap/Checked.lean`: the error is asked for before the function of `MathDef.lean`, which gives
a default. The messages are those of CPython 3.12.
-/

namespace Libraries.math

open PastaLean

variable {α β γ : Type} {m : Type → Type} [Monad m] [MonadExceptOf PyException m]

/-- `r`, unless the argument is outside of the domain. -/
@[macro_inline]
def domainM (outside : Bool) (r : γ) (message : String := "math domain error") : m γ :=
  orRaiseM (if outside then some (.Raise "ValueError" message) else none) r

/-- `r`, unless it is infinite and the arguments are not. -/
def rangeM (finite : Bool) (r : Float) : m Float :=
  orRaiseM (if r.isInf && finite then some (.Raise "OverflowError" "math range error") else none) r

/-- `float(n)` of an argument that no float holds. -/
def argM [PyMathFloatArg α] [PyFloatError α] (x : α) : m Float :=
  orRaiseM (PyFloatError.error? x) (toFloat x)

section
variable [PyMathFloatArg α] [PyFloatError α] [PyMathFloatArg β] [PyFloatError β]

def pyMathSqrtM (x : α) : m Float := do let v ← argM x; domainM (v < 0.0) (pyMathSqrt v)
def pyMathSinM (x : α) : m Float := do let v ← argM x; domainM v.isInf (pyMathSin v)
def pyMathCosM (x : α) : m Float := do let v ← argM x; domainM v.isInf (pyMathCos v)
def pyMathTanM (x : α) : m Float := do let v ← argM x; domainM v.isInf (pyMathTan v)
def pyMathAsinM (x : α) : m Float := do let v ← argM x; domainM (v > 1.0 || v < -1.0) (pyMathAsin v)
def pyMathAcosM (x : α) : m Float := do let v ← argM x; domainM (v > 1.0 || v < -1.0) (pyMathAcos v)
def pyMathLogM (x : α) : m Float := do let v ← argM x; domainM (v ≤ 0.0) (pyMathLog v)
def pyMathLog2M (x : α) : m Float := do let v ← argM x; domainM (v ≤ 0.0) (pyMathLog2 v)
def pyMathLog10M (x : α) : m Float := do let v ← argM x; domainM (v ≤ 0.0) (pyMathLog10 v)
def pyMathLog1pM (x : α) : m Float := do let v ← argM x; domainM (v ≤ -1.0) (pyMathLog1p v)
def pyMathExpM (x : α) : m Float := do let v ← argM x; rangeM v.isFinite (Float.exp v)
def pyMathExpm1M (x : α) : m Float := do let v ← argM x; rangeM v.isFinite (pyMathExpm1 v)
def pyMathSinhM (x : α) : m Float := do let v ← argM x; rangeM v.isFinite (Float.sinh v)
def pyMathCoshM (x : α) : m Float := do let v ← argM x; rangeM v.isFinite (Float.cosh v)

def pyMathPowM (x : α) (y : β) : m Float := do
  let a ← argM x
  let b ← argM y
  let r ← domainM ((a == 0.0 && b < 0.0) || (a < 0.0 && a.isFinite && b.isFinite && b.floor != b)) (Float.pow a b)
  rangeM (a.isFinite && b.isFinite) r

def pyMathFmodM (x : α) (y : β) : m Float := do
  let a ← argM x
  let b ← argM y
  domainM ((a.isInf && !b.isNaN) || (b == 0.0 && !a.isNaN)) (pyMathFmod a b)

/-- `floor`, `ceil`, `trunc`: no `int` is infinite or not a number. -/
def pyMathFloorM (x : α) : m Int := do let v ← argM x; orRaiseM (pyFloatToIntError? v) (pyMathFloor x)
def pyMathCeilM (x : α) : m Int := do let v ← argM x; orRaiseM (pyFloatToIntError? v) (pyMathCeil x)
def pyMathTruncM (x : α) : m Int := do let v ← argM x; orRaiseM (pyFloatToIntError? v) (pyMathTrunc x)

def pyMathDistM (p : List α) (q : List β) : m Float :=
  domainM (p.length != q.length) (pyMathDist p q) "both points must have the same number of dimensions"

end

def pyMathFactorialM (n : Int) : m Int :=
  domainM (n < 0) (pyMathFactorial n) "factorial() not defined for negative values"

def pyMathIsqrtM (n : Int) : m Int :=
  domainM (n < 0) (pyMathIsqrt n) "isqrt() argument must be nonnegative"

def pyMathCombM (n k : Int) : m Int := do
  domainM (n < 0) () "n must be a non-negative integer"
  domainM (k < 0) (pyMathComb n k) "k must be a non-negative integer"

def pyMathPermM (n k : Int) : m Int := do
  domainM (n < 0) () "n must be a non-negative integer"
  domainM (k < 0) (pyMathPerm n k) "k must be a non-negative integer"

/-- `math.pow` in exact mode, where an integer has no negative power. -/
def pyMathPowExactM [Monoid α] (x : α) (y : Int) : m α :=
  orRaiseM (if y < 0 then some (.Raise "Unsupported" "math.pow with a negative exponent, in exact mode") else none)
    (pyMathPowExact x y)

/-! In exact mode, over `ℝ`: a domain, and nothing too large. -/

section
variable [PyMathRealArg α]
open Classical

noncomputable def pyMathSqrtRM (x : α) : m ℝ := domainM (decide (PyMathRealArg.toReal x < 0)) (pyMathSqrtR x)
noncomputable def pyMathLogRM (x : α) : m ℝ := domainM (decide (PyMathRealArg.toReal x ≤ 0)) (pyMathLogR x)

end

end Libraries.math
