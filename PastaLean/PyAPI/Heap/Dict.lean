import PastaLean.PyAPI.Dicts
import PastaLean.PyAPI.Types
import PastaLean.PyAPI.PyAny
import PastaLean.PyAPI.CommonProtocols
import PastaLean.PyAPI.Heap.Items

/-!
# Heap runtime — the content of a dict held by reference

Python's dict keeps the order of insertion, and a program can see it (`for k in d`, `list(d)`, `print(d)`):
`Std.HashMap` does not. Under `--heap` a dict cell is a `PyOrdDict`, the pairs in Python's order.
-/

namespace PastaLean

variable {κ ν : Type}

structure PyOrdDict (κ ν : Type) where
  items : List (κ × ν)
  deriving Repr, DecidableEq, Inhabited

namespace PyOrdDict

def keys (d : PyOrdDict κ ν) : List κ := d.items.map (·.1)

variable [BEq κ]

def get? (d : PyOrdDict κ ν) (k : κ) : Option ν := d.items.lookup k

def has (d : PyOrdDict κ ν) (k : κ) : Bool := (d.get? k).isSome

/-- A key that is there keeps its place and its first spelling, as in Python; a new one goes to the end. -/
def insert (d : PyOrdDict κ ν) (k : κ) (v : ν) : PyOrdDict κ ν :=
  if d.has k then ⟨d.items.map fun p => if k == p.1 then (p.1, v) else p⟩ else ⟨d.items ++ [(k, v)]⟩

def erase (d : PyOrdDict κ ν) (k : κ) : PyOrdDict κ ν := ⟨d.items.filter fun p => !(k == p.1)⟩

def insertAll (d : PyOrdDict κ ν) (pairs : List (κ × ν)) : PyOrdDict κ ν :=
  pairs.foldl (fun d p => d.insert p.1 p.2) d

def ofList (pairs : List (κ × ν)) : PyOrdDict κ ν := insertAll ⟨[]⟩ pairs

/-! ## What a program sees of the order -/

theorem lookup_isSome [LawfulBEq κ] (xs : List (κ × ν)) (k : κ) :
    (xs.lookup k).isSome ↔ k ∈ xs.map (·.1) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨a, v⟩ := p
    by_cases h : k = a
    · simp [List.lookup, h]
    · simp [List.lookup, h, beq_eq_false_iff_ne.mpr h, ih]

theorem has_iff [LawfulBEq κ] (d : PyOrdDict κ ν) (k : κ) : d.has k = true ↔ k ∈ d.keys :=
  lookup_isSome d.items k

/-- `d[k] = v`: a key that is there keeps its place, another goes to the end. -/
theorem keys_insert [LawfulBEq κ] (d : PyOrdDict κ ν) (k : κ) (v : ν) :
    (d.insert k v).keys = if k ∈ d.keys then d.keys else d.keys ++ [k] := by
  simp only [insert, has_iff]
  split
  · simp only [keys, List.map_map]
    exact List.map_congr_left fun p _ => by simp only [Function.comp]; split <;> rfl
  · simp [keys]

theorem keys_erase [LawfulBEq κ] (d : PyOrdDict κ ν) (k : κ) :
    (d.erase k).keys = d.keys.filter fun a => !(k == a) := by
  simp only [erase, keys, List.filter_map]; rfl

/-- A key that is taken out and put back is the last one. -/
theorem keys_erase_insert [LawfulBEq κ] (d : PyOrdDict κ ν) (k : κ) (v : ν) :
    ((d.erase k).insert k v).keys = (d.keys.filter fun a => !(k == a)) ++ [k] := by
  rw [keys_insert, keys_erase, ite_eq_right (by simp)]

theorem lookup_other [LawfulBEq κ] (xs : List (κ × ν)) {k b : κ} (w : ν) (h : k ≠ b) :
    ((b, w) :: xs).lookup k = xs.lookup k := by
  simp only [List.lookup, beq_eq_false_iff_ne.mpr h]

theorem lookup_replace [LawfulBEq κ] (xs : List (κ × ν)) (k a : κ) (v : ν) :
    (xs.map fun p => if k == p.1 then (p.1, v) else p).lookup a =
      if a == k && (xs.lookup k).isSome then some v else xs.lookup a := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨b, w⟩ := p
    by_cases hk : k = b
    · subst hk; by_cases ha : a = k <;> simp [List.lookup, ha, beq_eq_false_iff_ne.mpr, ih]
    · by_cases ha : a = b
      · subst ha; simp [List.lookup, beq_eq_false_iff_ne.mpr hk, beq_eq_false_iff_ne.mpr (Ne.symm hk)]
      · rw [List.map_cons, lookup_other xs w hk, lookup_other xs w ha, ← ih]
        simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte, lookup_other _ w ha]

theorem lookup_snoc [LawfulBEq κ] (xs : List (κ × ν)) (k a : κ) (v : ν) :
    (xs ++ [(k, v)]).lookup a = ((xs.lookup a).or (if a == k then some v else none)) := by
  induction xs with
  | nil => by_cases h : a = k <;> simp [List.lookup, h, beq_eq_false_iff_ne.mpr]
  | cons p xs ih =>
    obtain ⟨b, w⟩ := p
    by_cases h : a = b
    · simp [List.lookup, h]
    · simpa [List.lookup, beq_eq_false_iff_ne.mpr h] using ih

/-- `d[k] = v` is read back at `k`; the other keys keep their values. -/
theorem get?_insert [LawfulBEq κ] (d : PyOrdDict κ ν) (k a : κ) (v : ν) :
    (d.insert k v).get? a = if a == k then some v else d.get? a := by
  by_cases h : d.has k = true
  · rw [insert, ite_eq_left h]
    simp only [has, get?] at h
    simp only [get?, lookup_replace, h, Bool.and_true]
  · rw [insert, ite_eq_right h, get?, lookup_snoc]
    simp only [has, get?] at h
    by_cases e : a = k
    · subst e; simp [Option.not_isSome_iff_eq_none.mp h]
    · simp [get?, beq_eq_false_iff_ne.mpr e]

theorem get?_erase_other [LawfulBEq κ] (d : PyOrdDict κ ν) {k a : κ} (ne : a ≠ k) :
    (d.erase k).get? a = d.get? a := by
  obtain ⟨xs⟩ := d
  simp only [erase, get?]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    by_cases e' : k = p.1
    · have : a ≠ p.1 := fun h => ne (h.trans e'.symm)
      simp_all [List.lookup, List.filter, beq_eq_false_iff_ne.mpr this]
    · by_cases e : a = p.1 <;> simp_all [List.lookup, List.filter, beq_eq_false_iff_ne.mpr]

end PyOrdDict

/-! ## Python's operations -/

variable [BEq κ]

instance [Inhabited ν] : PyGetItem (PyOrdDict κ ν) κ ν where
  getItem d k := match d.get? k with | some v => v | none => pyPanic "KeyError"
instance : PySetItem (PyOrdDict κ ν) κ ν := ⟨PyOrdDict.insert⟩
instance : PyDelItem (PyOrdDict κ ν) κ := ⟨PyOrdDict.erase⟩
instance [PyPrintable κ] : PyItemError (PyOrdDict κ ν) κ where
  itemError? use d k := pyKeyError? use (d.has k) (pyReprify k)
instance : PyContains (PyOrdDict κ ν) κ := ⟨PyOrdDict.has⟩
instance : PyUpdate (PyOrdDict κ ν) (PyOrdDict κ ν) := ⟨fun d other => d.insertAll other.items⟩
instance : PyUpdate (PyOrdDict κ ν) (List (κ × ν)) := ⟨PyOrdDict.insertAll⟩

/-- Python's `==` of two dicts does not see the order. -/
instance [BEq ν] : BEq (PyOrdDict κ ν) where
  beq a b := a.items.length == b.items.length && a.items.all fun (k, v) => b.get? k == some v

omit [BEq κ]
instance : PyLen (PyOrdDict κ ν) := ⟨fun d => d.items.length⟩
instance : PyIterable (PyOrdDict κ ν) κ := ⟨PyOrdDict.keys⟩
instance : PyIterStep (PyOrdDict κ ν) κ where
  size d := d.items.length
  step d start i := if d.items.length = start then .ok d.keys[i]?
    else .error (.Raise "RuntimeError" "dictionary changed size during iteration")
instance : PyKeys (PyOrdDict κ ν) κ := ⟨PyOrdDict.keys⟩
instance : PyAnys (PyOrdDict κ ν) ν := ⟨fun d => d.items.map (·.2)⟩
instance : PyItems (PyOrdDict κ ν) κ ν := ⟨PyOrdDict.items⟩
instance : PyClear (PyOrdDict κ ν) := ⟨fun _ => ⟨[]⟩⟩
instance : PyTruthy (PyOrdDict κ ν) := ⟨fun d => !d.items.isEmpty⟩
instance : PyBool (PyOrdDict κ ν) := ⟨fun d => !d.items.isEmpty⟩
instance [Ord κ] : PySort (PyOrdDict κ ν) κ := ⟨fun d => pySort d.keys⟩
instance [PyPrintable κ] [PyPrintable ν] : PyPrintable (PyOrdDict κ ν) where
  pyStringify d := "{" ++ ", ".intercalate (d.items.map fun (k, v) => s!"{pyReprify k}: {pyReprify v}") ++ "}"
instance [PyToValue κ] [PyToValue ν] : PyToValue (PyOrdDict κ ν) where
  toValue d := .dict (d.items.map fun (k, v) => (PyToValue.toValue k, PyToValue.toValue v))

instance : PyTyped (PyOrdDict κ ν) := ⟨fun _ => .dict .unknown .unknown⟩
instance [PyNoRef κ] [PyNoRef ν] : PyNoRef (PyOrdDict κ ν) := ⟨⟩

/-- `d.get(k)`. -/
def pyOrdGet? (d : PyOrdDict κ ν) (k : κ) : Option ν := d.get? k
/-- `d.get(k, default)`. -/
def pyOrdGetD (d : PyOrdDict κ ν) (k : κ) (default : ν) : ν := (d.get? k).getD default
/-- `d.setdefault(k, default)`, as a statement. -/
def pyOrdSetdefault (d : PyOrdDict κ ν) (k : κ) (default : ν) : PyOrdDict κ ν :=
  if d.has k then d else d.insert k default

end PastaLean
