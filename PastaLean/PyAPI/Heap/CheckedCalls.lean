import PastaLean.PyAPI.Heap.Checked
import PastaLean.PyAPI.Heap.Items
import PastaLean.PyAPI.Builtins
import PastaLean.PyAPI.Strings
import PastaLean.PyAPI.Sets
import PastaLean.PyAPI.CommonProtocols
import PastaLean.PyAPI.PyAny

/-!
# Heap runtime — calls and items that raise

`int`, `float`, `chr`, `ord`, `min`, `max`, `next`, `index`, `split`, `remove`, a slice and `v[i]` on a value that
no cell holds, in a monad with Python's exceptions. As in `Checked.lean`, each asks for the error before the pure
operation, which gives a default. A type without an instance has no checked operation, and the code is refused.
`Unsupported` is no exception of Python: it ends what the model cannot decide.
-/

namespace PastaLean

variable {α β γ κ : Type}

/-! ## The errors -/

/-- A text that is no number here. Python also takes the digits and the spaces of Unicode, which the pure
operations do not read. -/
def pyTextError (s message : String) : PyException :=
  if s.any fun c => c.toNat ≥ 128 || (c.toNat < 32 && !c.isWhitespace) then
    .Raise "Unsupported" "a number written with characters outside of ASCII"
  else .Raise "ValueError" message

class PyIntError (α : Type) where
  error? : α → Option PyException

/-- CPython refuses to read more than 4300 digits, unless the program says otherwise. -/
def pyIntTextError? (s : String) : Option PyException :=
  if (pyParseIntLiteral? s).isNone then
    some (pyTextError s s!"invalid literal for int() with base 10: {pyReprString s}")
  else
    let digits := (s.toList.filter Char.isDigit).length
    if digits ≤ 4300 then none
    else some <| .Raise "ValueError" <| "Exceeds the limit (4300 digits) for integer string conversion: value has "
      ++ s!"{digits} digits; use sys.set_int_max_str_digits() to increase the limit"

instance : PyIntError Int := ⟨fun _ => none⟩
instance : PyIntError Nat := ⟨fun _ => none⟩
instance : PyIntError Bool := ⟨fun _ => none⟩
instance : PyIntError Rat := ⟨fun _ => none⟩
instance : PyIntError String := ⟨pyIntTextError?⟩

def pyFloatToIntError? (x : Float) : Option PyException :=
  if x.isNaN then some (.Raise "ValueError" "cannot convert float NaN to integer")
  else if x.isInf then some (.Raise "OverflowError" "cannot convert float infinity to integer")
  else none

instance : PyIntError Float := ⟨pyFloatToIntError?⟩
instance : PyIntError PyAny where
  error?
    | .int _ | .bool _ | .float _ => none
    | .str s => pyIntTextError? s
    | _ => some (.Raise "TypeError" "int() argument must be a string, a bytes-like object or a real number")

/-- `int(s, base)`, for a base from 2 to 36. -/
def pyParseIntBase (s : String) (base : Int) : Except PyException Int := do
  if base == 0 then throw (.Raise "Unsupported" "int() with base 0")
  if base < 2 || base > 36 then throw (.Raise "ValueError" "int() base must be >= 2 and <= 36, or 0")
  let (neg, body) := match s.trimAscii.toString.toList with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let body := match base, body with
    | 16, '0' :: 'x' :: cs | 16, '0' :: 'X' :: cs | 8, '0' :: 'o' :: cs | 8, '0' :: 'O' :: cs
    | 2, '0' :: 'b' :: cs | 2, '0' :: 'B' :: cs => if cs.head? == some '_' then cs.drop 1 else cs
    | _, cs => cs
  let digit? (c : Char) : Option Nat :=
    let d := if c.isDigit then c.toNat - '0'.toNat
      else if c.isAlpha then c.toLower.toNat - 'a'.toNat + 10 else 36
    if d < base.toNat then some d else none
  let groups := (String.ofList body).splitOn "_"
  match groups.any String.isEmpty, (body.filter (· != '_')).mapM digit? with
  | false, some digits =>
    let n : Nat := digits.foldl (fun n d => n * base.toNat + d) 0
    return if neg then -n else n
  | _, _ => throw (pyTextError s s!"invalid literal for int() with base {base}: {pyReprString s}")

class PyFloatError (α : Type) where
  error? : α → Option PyException

def pyFloatTextError? (s : String) : Option PyException :=
  if (pyParseFloat? s).isSome then none
  else some (pyTextError s s!"could not convert string to float: {pyReprString s}")

instance : PyFloatError Int := ⟨pyFloatIntError?⟩
instance : PyFloatError Nat := ⟨(pyFloatIntError? ·)⟩
instance : PyFloatError Bool := ⟨fun _ => none⟩
instance : PyFloatError Rat := ⟨fun _ => none⟩
instance : PyFloatError Float := ⟨fun _ => none⟩
instance : PyFloatError String := ⟨pyFloatTextError?⟩
instance : PyFloatError PyAny where
  error?
    | .int n => pyFloatIntError? n
    | .bool _ | .float _ => none
    | .str s => pyFloatTextError? s
    | _ => some (.Raise "TypeError" "float() argument must be a string or a real number")

/-- A surrogate is a character of Python and none of Lean. -/
def pyChrError? (n : Int) : Option PyException :=
  if n < 0 || n > 0x10FFFF then some (.Raise "ValueError" "chr() arg not in range(0x110000)")
  else if 0xD800 ≤ n && n ≤ 0xDFFF then some (.Raise "Unsupported" "chr() of a surrogate")
  else none

def pyOrdError? (s : String) : Option PyException :=
  if s.length == 1 then none
  else some (.Raise "TypeError" s!"ord() expected a character, but string of length {s.length} found")

def pyStepError? (step : Option Int) : Option PyException :=
  if step == some 0 then some (.Raise "ValueError" "slice step cannot be zero") else none

/-- The first item of `use(xs)` is missing. -/
def pyEmptyError? (use : String) (xs : List α) : Option PyException :=
  if xs.isEmpty then some (.Raise "ValueError" s!"{use}() iterable argument is empty") else none

/-! ## Items of a value -/

instance : PyItemError String Int where
  itemError? use s i := (pyIndexError? use s.length i).map fun _ => pyIndexFault "string index out of range" i

instance [PyIterable (α × β) α] : PyItemError (α × β) Int where
  itemError? use p i :=
    (pyIndexError? use (pyIter p).length i).map fun _ => pyIndexFault "tuple index out of range" i

instance [Inhabited α] [PyItemError α κ] : PyItemError (Option α) κ where
  itemError? use o i := match o with
    | some c => pyItemError? use c i
    | none => some (.Raise "TypeError" "'NoneType' object is not subscriptable")

/-! ## `index` and `remove`: by `==` of the values, so not for what is held by reference -/

/-- Python's `start`, as a position. -/
def pyStartAt (n : Nat) (start : Int) : Nat :=
  if start < 0 then (n + start).toNat else start.toNat

class PyIndexFrom (α β : Type) where
  indexFrom : α → β → Int → Except PyException Int

instance [DecidableEq α] [PyPrintable α] [PyNoRef α] : PyIndexFrom (List α) α where
  indexFrom xs x start :=
    let lo := pyStartAt xs.length start
    match (xs.drop lo).findIdx? (· = x) with
    | some i => .ok (lo + i)
    | none => .error (.Raise "ValueError" s!"{pyReprify x} is not in list")

instance [PyIndexFrom (List α) α] : PyIndexFrom (Array α) α where
  indexFrom xs := PyIndexFrom.indexFrom xs.toList

instance : PyIndexFrom String String where
  indexFrom s sub start :=
    let lo := pyStartAt s.length start
    let rec find (cs : List Char) (i : Nat) : Option Nat :=
      if sub.toList.isPrefixOf cs then some i
      else match cs with
        | [] => none
        | _ :: cs => find cs (i + 1)
    match if lo ≤ s.length then find (s.toList.drop lo) lo else none with
    | some i => .ok i
    | none => .error (.Raise "ValueError" "substring not found")

class PyRemoveError (α β : Type) where
  removeError? : α → β → Option PyException

instance [DecidableEq α] [PyNoRef α] : PyRemoveError (List α) α where
  removeError? xs x := if x ∈ xs then none else some (.Raise "ValueError" "list.remove(x): x not in list")

instance [BEq α] [Hashable α] [PyPrintable α] [PyNoRef α] : PyRemoveError (PySet α) α where
  removeError? s x := if s.mem.contains x then none else some (.Raise "KeyError" (pyReprify x))

/-! ## `a, b = v` -/

/-- What `a, b = v` goes through: the items of a value, or of what a reference holds. -/
class PyUnpackItems (m : Type → Type) (α : Type) (β : outParam Type) where
  items : α → m (List β)

instance {m : Type → Type} [Pure m] : PyUnpackItems m (List α) α := ⟨pure⟩
instance {m : Type → Type} [Pure m] : PyUnpackItems m String String := ⟨fun s => pure (pyIter s)⟩
instance {V : Type} {m : Type → Type} [IsHeapMonad m V] [Storable V (List α)] [MonadLiftT (HeapM V) m] :
    PyUnpackItems m (Ref (List α)) α := ⟨readRefM⟩

/-- `k` items for `n` names, or for `n` names and a starred one. -/
def pyUnpackError? (n : Nat) (star : Bool) (k : Nat) : Option PyException :=
  if k < n then
    let least := if star then "at least " else ""
    some (.Raise "ValueError" s!"not enough values to unpack (expected {least}{n}, got {k})")
  else if !star && n < k then some (.Raise "ValueError" s!"too many values to unpack (expected {n})")
  else none

/-! ## The operations -/

section
variable {m : Type → Type} [Monad m] [MonadExceptOf PyException m]

/-- The items of `v`, once there are as many as names. -/
def pyUnpackM [PyUnpackItems m α β] (n : Nat) (star : Bool) (v : α) : m (List β) := do
  let xs ← PyUnpackItems.items v
  orRaiseM (pyUnpackError? n star xs.length) xs

/-- `a, b = map(f, xs)`: `f` is not called on the items after the first one too many. -/
def pyUnpackMapM [PyIterable α β] (n : Nat) (star : Bool) (f : β → m γ) (v : α) : m (List γ) := do
  let xs := pyIter v
  let ys ← (if star then xs else xs.take (n + 1)).mapM f
  orRaiseM (pyUnpackError? n star ys.length) ys

def pyRoundM (x : Float) : m Int :=
  orRaiseM (pyFloatToIntError? x) (pyRound x)

def pyIntM [PyIntCast α] [PyIntError α] (x : α) : m Int := do
  orRaiseM (PyIntError.error? x) ()
  return pyInt x

def pyIntBaseM (s : String) (base : Int) : m Int :=
  match pyParseIntBase s base with
  | .ok n => pure n
  | .error e => throw e

def pyFloatM [PyFloatCast α] [PyFloatError α] (x : α) : m Float := do
  orRaiseM (PyFloatError.error? x) ()
  return pyFloat x

def pyRatM [PyRatCast α] [PyFloatError α] (x : α) : m Rat := do
  orRaiseM (PyFloatError.error? x) ()
  return pyRat x

def pyChrM (n : Int) : m String := do
  orRaiseM (pyChrError? n) ()
  return pyChr n

def pyOrdM (s : String) : m Int := do
  orRaiseM (pyOrdError? s) ()
  return pyOrd s

def pyMinM [PyIterable α β] [Ord β] [Inhabited β] (xs : α) : m β := do
  orRaiseM (pyEmptyError? "min" (pyIter xs)) ()
  return pyMin xs

def pyMaxM [PyIterable α β] [Ord β] [Inhabited β] (xs : α) : m β := do
  orRaiseM (pyEmptyError? "max" (pyIter xs)) ()
  return pyMax xs

def pyMinByM [PyIterable α β] [Ord κ] [Inhabited β] (key : β → κ) (xs : α) : m β := do
  orRaiseM (pyEmptyError? "min" (pyIter xs)) ()
  return pyMinBy key xs

def pyMaxByM [PyIterable α β] [Ord κ] [Inhabited β] (key : β → κ) (xs : α) : m β := do
  orRaiseM (pyEmptyError? "max" (pyIter xs)) ()
  return pyMaxBy key xs

def pyFirstM [PyIterable α β] (xs : α) : m β :=
  match pyIter xs with
  | x :: _ => pure x
  | [] => throw (.Raise "StopIteration" "")

/-- `map(f, xs)` where `f` may fail, for a caller that goes through all the items at once. -/
def pyMapM [PyIterable α β] (f : β → m γ) (xs : α) : m (List γ) :=
  (pyIter xs).mapM f

def pyIndexM [PyIndexFrom α β] (xs : α) (x : β) (start : Int := 0) : m Int :=
  match PyIndexFrom.indexFrom xs x start with
  | .ok i => pure i
  | .error e => throw e

def pyStringSplitM (s : String) (sep : String := splitNoSepSentinel) : m (List String) := do
  orRaiseM (if sep.isEmpty then some (.Raise "ValueError" "empty separator") else none) ()
  return pyStringSplit s sep

def pyPartitionM (s sep : String) : m (String × String × String) := do
  orRaiseM (if sep.isEmpty then some (.Raise "ValueError" "empty separator") else none) ()
  return pyPartition s sep

def pyFillM (fill : String) (r : String) : m String :=
  orRaiseM (if fill.length == 1 then none
    else some (.Raise "TypeError" "The fill character must be exactly one character long")) r

def pyStringCenterM (s : String) (width : Int) (fill : String) : m String := pyFillM fill (pyStringCenter s width fill)
def pyStringLjustM (s : String) (width : Int) (fill : String) : m String := pyFillM fill (pyStringLjust s width fill)
def pyStringRjustM (s : String) (width : Int) (fill : String) : m String := pyFillM fill (pyStringRjust s width fill)

def pySliceM [PySlice α] (xs : α) (start stop step : Option Int) : m α := do
  orRaiseM (pyStepError? step) ()
  return pySlice xs start stop step

def pyStringSliceStepM (s : String) (start stop step : Option Int) : m String := do
  orRaiseM (pyStepError? step) ()
  return pyStringSliceStep s start stop step

/-- `pow(base, exp, modulus)`. -/
def pyPowModM (base exp modulus : Int) : m Int := do
  orRaiseM (if modulus == 0 then some (.Raise "ValueError" "pow() 3rd argument cannot be 0")
    else if exp < 0 && Int.gcd base modulus != 1 then
      some (.Raise "ValueError" "base is not invertible for the given modulus")
    else none) ()
  return pyPow base exp modulus

/-- `c[i]` on a value. -/
def pyItemM [PyGetItem α κ β] [PyItemError α κ] (c : α) (i : κ) : m β := do
  orRaiseM (pyItemError? .get c i) ()
  return pyGetItem c i

end

section
variable {V : Type}

def removeRef [Storable V α] [PyRemove α β] [PyRemoveError α β] (r : Ref α) (x : β) : HeapM V Unit := do
  let c ← readRef r
  orRaiseM (PyRemoveError.removeError? c x) ()
  writeRef r (pyRemove c x)

/-- `r.remove(x)` in any heap monad `m`. -/
def removeM {m : Type → Type} [IsHeapMonad m V] [Storable V α] [MonadLiftT (HeapM V) m]
    [PyRemove α β] [PyRemoveError α β] (r : Ref α) (x : β) : m Unit :=
  liftM (removeRef (V := V) r x)

end

end PastaLean
