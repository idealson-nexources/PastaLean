import PastaLean.PyVerify.Strict.Lists

/-!
# Strict translation — functions of one file that call each other, on the heap

Straight functions with locals on integers, lists of integers and lists of such lists: `append`, `len`, items, `+ - *`,
and calls of functions of the same file, as a value, as a statement or inside of an argument. Lists are cells and names
are references: a function may give back a list that it was given, and it is the same one.

The functions are numbered, each one calling only those before it: there is no recursion. `table` gives a meaning to
each; `Fn.meaning` is the meaning of one body, given those of the functions that it calls.

Python does not check an annotation. `inner_arguments` says that the type of each argument of an inner call follows from
the types of the arguments of the function itself: the calls are made with lists that are there and hold integers.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PastaLean.Strict.Calls
open Lists (REnv Inside nth indexErrorAt argInts argRefs)

/-- One syntax for integers, references and arguments: `int`, `ref` and `args` read it each in its way, and what is none
of theirs is a `misuse`, which the check `typed` excludes. -/
inductive Term
  | lit (n : Int) | var (x : Nat) | neg (a : Term) | bin (o : Op) (a b : Term)
  | len (xs : Term) | rowCount (x : Nat) | item (xs k : Term)
  /-- `rows[k]`, a list. -/
  | row (x : Nat) (k : Term)
  /-- `[a, b]`, a new list. -/
  | new (items : Term)
  | call (f : Nat) (args : Term)
  | nil | int (a : Term) (rest : Term) | ref (a : Term) (rest : Term) | rows (x : Nat) (rest : Term)
  deriving Repr, DecidableEq, Inhabited

inductive Res | int | ref | none
  deriving Repr, DecidableEq, Inhabited

inductive Step
  | set (x : Nat) (a : Term) | bind (x : Nat) (a : Term) | push (xs a : Term)
  /-- A call as a statement: what it gives is dropped. -/
  | run (res : Res) (f : Nat) (args : Term)
  /-- `for i in src:` with nothing but appends in it. -/
  | each (i : Nat) (src : Term) (body : List (Term × Term))
  deriving Repr, DecidableEq, Inhabited

inductive Exit | int (a : Term) | ref (a : Term) | none | raise (msg : String)
  deriving Repr, DecidableEq, Inhabited

structure Fn where
  params : List Ty
  body : List Step
  exit : Exit
  deriving Repr, DecidableEq, Inhabited

def Exit.res : Exit → Res | .int _ => .int | .ref _ => .ref | _ => .none

/-! ## Meaning -/

abbrev WEnv := Nat → Ref (List (Ref (List Int)))

/-- What a function does with its arguments; only the field of its result is used. -/
structure Meaning (V : Type) where
  int : List Arg → HeapM V Int
  ref : List Arg → HeapM V (Ref (List Int))
  unit : List Arg → HeapM V Unit

abbrev Table (V : Type) := Nat → Meaning V

def argRows (args : List Arg) : WEnv := fun x => match args[x]? with | some (.rows r) => r | _ => ⟨0⟩

section
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))]

mutual
/-- Left to right: what is called or indexed, then the arguments or the index, then the operation. -/
def Term.runInt (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V Int
  | .lit n => pure n
  | .var x => pure (e x)
  | .neg a => do return -(← a.runInt T e r w)
  | .bin o a b => do
    let m ← a.runInt T e r w
    let n ← b.runInt T e r w
    return o.eval m n
  | .len a => do
    let c ← a.runRef T e r w
    let xs ← readRef c
    return (xs.length : Int)
  | .rowCount x => do
    let xs ← readRef (w x)
    return (xs.length : Int)
  | .item a k => do
    let c ← a.runRef T e r w
    let k ← k.runInt T e r w
    let xs ← readRef c
    if Inside xs k then return nth xs k else throw (indexErrorAt k)
  | .call f as => do (T f).int (← as.runArgs T e r w)
  | _ => misuse

def Term.runRef (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V (Ref (List Int))
  | .var x => pure (r x)
  | .row x k => do listRefAt (w x) (← k.runInt T e r w)
  | .new as => do alloc (← as.runInts T e r w)
  | .call f as => do (T f).ref (← as.runArgs T e r w)
  | _ => misuse

def Term.runArgs (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V (List Arg)
  | .nil => pure []
  | .int a rest => do
    let v ← a.runInt T e r w
    let vs ← rest.runArgs T e r w
    return .int v :: vs
  | .ref a rest => do
    let v ← a.runRef T e r w
    let vs ← rest.runArgs T e r w
    return .ints v :: vs
  | .rows x rest => do
    let vs ← rest.runArgs T e r w
    return .rows (w x) :: vs
  | _ => misuse

def Term.runInts (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V (List Int)
  | .nil => pure []
  | .int a rest => do
    let v ← a.runInt T e r w
    let vs ← rest.runInts T e r w
    return v :: vs
  | _ => misuse
end

/-- The appends of one turn: the place, then the integer, then the write. -/
def pushes (T : Table V) (e : Env) (r : REnv) (w : WEnv) : List (Term × Term) → HeapM V Unit
  | [] => pure ()
  | (xs, a) :: rest => do
    let c ← xs.runRef T e r w
    let v ← a.runInt T e r w
    modifyRef c (· ++ [v])
    pushes T e r w rest

/-- The turns from the item `n` on. The list is read at each turn, as it is then: when the body makes it longer, the
loop goes on over what was added. `turns_done` and `turns_next` say what it does. -/
def turnsFrom (c : Ref (List Int)) (body : Int → HeapM V Unit) (n : Nat) : HeapM V Nat :=
  forIn Lean.Loop.mk n fun _ n => do
    match (← readRef c)[n]? with
    | none => return .done n
    | some x => do
      body x
      return .yield (n + 1)

/-- The steps in order, then `last` with the names as they are at the end. -/
def steps {γ : Type} (T : Table V) (w : WEnv) (last : Env → REnv → HeapM V γ) : List Step → Env → REnv → HeapM V γ
  | [], e, r => last e r
  | .set x a :: rest, e, r => do steps T w last rest (e.set x (← a.runInt T e r w)) r
  | .bind x a :: rest, e, r => do steps T w last rest e (r.set x (← a.runRef T e r w))
  | .push xs a :: rest, e, r => do
    let c ← xs.runRef T e r w
    let v ← a.runInt T e r w
    modifyRef c (· ++ [v])
    steps T w last rest e r
  | .run .int f as :: rest, e, r => do
    let _ ← (T f).int (← as.runArgs T e r w)
    steps T w last rest e r
  | .run .ref f as :: rest, e, r => do
    let _ ← (T f).ref (← as.runArgs T e r w)
    steps T w last rest e r
  | .run .none f as :: rest, e, r => do
    (T f).unit (← as.runArgs T e r w)
    steps T w last rest e r
  | .each i src body :: rest, e, r => do
    let c ← src.runRef T e r w
    let _ ← readRef c
    let _ ← turnsFrom c (fun x => pushes T (e.set i x) r w body) 0
    steps T w last rest e r

def Exit.runInt (T : Table V) (w : WEnv) (x : Exit) (e : Env) (r : REnv) : HeapM V Int :=
  match x with | .int a => a.runInt T e r w | _ => misuse
def Exit.runRef (T : Table V) (w : WEnv) (x : Exit) (e : Env) (r : REnv) : HeapM V (Ref (List Int)) :=
  match x with | .ref a => a.runRef T e r w | _ => misuse
def Exit.runUnit (x : Exit) (_ : Env) (_ : REnv) : HeapM V Unit :=
  match x with | .none => pure () | .raise msg => throw (.Raise "ValueError" msg) | _ => misuse

def Fn.meaning (T : Table V) (fn : Fn) : Meaning V where
  int as := steps T (argRows as) (fn.exit.runInt T (argRows as)) fn.body (argInts as) (argRefs as)
  ref as := steps T (argRows as) (fn.exit.runRef T (argRows as)) fn.body (argInts as) (argRefs as)
  unit as := steps T (argRows as) fn.exit.runUnit fn.body (argInts as) (argRefs as)

/-- The functions, the last one first: the function `n` calls only those with a smaller number. -/
def table : List Fn → Table V
  | [], _ => ⟨fun _ => misuse, fun _ => misuse, fun _ => misuse⟩
  | fn :: before, n => if n = before.length then fn.meaning (table before) else table before n
end

/-! ## The check -/

/-- No loop. Of a function with a loop nothing says that it ends, so it calls nothing and nothing calls it. -/
def Fn.plain (fn : Fn) : Bool := fn.body.all fun | .each .. => false | _ => true

/-- The slots bound so far, by their kind, and the functions that may be called. -/
structure Known where
  ints : List Nat
  refs : List Nat
  rows : List Nat
  fns : List Fn

def Known.fn? (k : Known) (f : Nat) : Option Fn :=
  if f < k.fns.length then k.fns[k.fns.length - 1 - f]?.filter (·.plain) else none

mutual
def Term.isInt (k : Known) : Term → Bool
  | .lit _ => true
  | .var x => k.ints.contains x
  | .neg a => a.isInt k
  | .bin _ a b => a.isInt k && b.isInt k
  | .len a => a.isRef k
  | .rowCount x => k.rows.contains x
  | .item a i => a.isRef k && i.isInt k
  | .call f as => match k.fn? f with | some g => g.exit.res == .int && as.fits k g.params | none => false
  | _ => false

def Term.isRef (k : Known) : Term → Bool
  | .var x => k.refs.contains x
  | .row x i => k.rows.contains x && i.isInt k
  | .new as => as.areInts k
  | .call f as => match k.fn? f with | some g => g.exit.res == .ref && as.fits k g.params | none => false
  | _ => false

/-- The arguments have the types of the parameters, one for each. -/
def Term.fits (k : Known) : Term → List Ty → Bool
  | .nil, [] => true
  | .int a rest, .int :: ts => a.isInt k && rest.fits k ts
  | .ref a rest, .ints :: ts => a.isRef k && rest.fits k ts
  | .rows x rest, .rows :: ts => k.rows.contains x && rest.fits k ts
  | _, _ => false

def Term.areInts (k : Known) : Term → Bool
  | .nil => true
  | .int a rest => a.isInt k && rest.areInts k
  | _ => false
end

def Exit.typed (k : Known) : Exit → Bool
  | .int a => a.isInt k | .ref a => a.isRef k | _ => true

/-- A name has one kind in the whole function. -/
def typedSteps (exit : Exit) : List Step → Known → Bool
  | [], k => exit.typed k
  | .set x a :: rest, k => a.isInt k && !k.refs.contains x && !k.rows.contains x && typedSteps exit rest { k with ints := x :: k.ints }
  | .bind x a :: rest, k => a.isRef k && !k.ints.contains x && !k.rows.contains x && typedSteps exit rest { k with refs := x :: k.refs }
  | .push xs a :: rest, k => xs.isRef k && a.isInt k && typedSteps exit rest k
  | .run res f as :: rest, k =>
    (match k.fn? f with | some g => g.exit.res == res && as.fits k g.params | none => false) && typedSteps exit rest k
  -- The target is not read after the loop: Python may have bound it, or not.
  | .each i src body :: rest, k =>
    src.isRef k && !k.ints.contains i && !k.refs.contains i && !k.rows.contains i &&
    body.all (fun (xs, a) => xs.isRef { k with ints := i :: k.ints } && a.isInt { k with ints := i :: k.ints }) &&
    typedSteps exit rest k

def Fn.typed (before : List Fn) (fn : Fn) : Bool :=
  typedSteps fn.exit fn.body ⟨Lists.slots .int fn.params, Lists.slots .ints fn.params, Lists.slots .rows fn.params,
    if fn.plain then before else []⟩

def typed : List Fn → Bool
  | [] => true
  | fn :: before => fn.typed before && typed before

/-! ## What the check gives: the types of the inner arguments

`table_good`: from arguments of the declared types, a function of a file that passes `typed` ends with a result of its
type, an `IndexError` or a `ValueError`; never with a `misuse` or a reference to nothing. The same holds when each
function refuses, by a `misuse`, arguments that are not those of its parameters (`guard`, `inner_arguments`): so no inner
call is ever made with such arguments, whatever the aliases between the lists and whatever is written before. -/

section
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))]

/-- The reference leads to a list of integers. -/
def There (H : Heap V) (r : Ref (List Int)) : Prop := ∃ xs : List Int, Cell H r xs

/-- No cell is a list of integers and a list of lists at once. -/
def Apart (V : Type) [Storable V (List Int)] [Storable V (List (Ref (List Int)))] : Prop :=
  ∀ v : V, (Storable.project v : Option (List Int)) = none ∨ (Storable.project v : Option (List (Ref (List Int)))) = none

/-- Two lists of different kinds are not at one address, even empty: what a caller has to know, for Python takes one empty list for both. -/
theorem Cell.different {α β : Type} [Storable V α] [Storable V β] {H : Heap V} {r : Ref α} {s : Ref β} {a : α} {b : β}
    (apart : ∀ v : V, (Storable.project v : Option α) = none ∨ (Storable.project v : Option β) = none)
    (x : Cell H r a) (y : Cell H s b) : r.addr ≠ s.addr := by
  intro e
  obtain ⟨v, hv, pv⟩ := x
  obtain ⟨w, hw, pw⟩ := y
  obtain rfl : v = w := by rw [e, hw] at hv; exact (Option.some.inj hv).symm
  rcases apart v with h | h <;> simp_all

def RowsThere (H : Heap V) (r : Ref (List (Ref (List Int)))) : Prop :=
  Apart V ∧ ∃ rs, Cell H r rs ∧ ∀ q ∈ rs, There H q

/-- The argument has the type `t` on this heap: `exact-int`, `live-int-list` or `live-list-of-int-lists`. -/
def Fit (H : Heap V) : Arg → Ty → Prop
  | .int _, .int => True
  | .ints r, .ints => There H r
  | .rows r, .rows => RowsThere H r
  | _, _ => False

/-- The heap that shows that the premises can hold together: a list of integers, and a list that has it as its item. -/
def sampleHeap (V : Type) [Storable V (List Int)] [Storable V (List (Ref (List Int)))] : Heap V where
  store := fun | 0 => some (Storable.inject [(5 : Int)]) | 1 => some (Storable.inject [(⟨0⟩ : Ref (List Int))]) | _ => none
  next := 2
  wf := fun | 0, h | 1, h => by omega | _ + 2, _ => rfl

def sampleArg : Ty → Arg
  | .int => .int 3 | .ints => .ints ⟨0⟩ | .rows => .rows ⟨1⟩ | .bool => .flag true | .flags => .flags ⟨2⟩

theorem premises_hold (ts : List Ty) (known : ∀ t ∈ ts, t = .int ∨ t = .ints ∨ t = .rows) (apart : .rows ∈ ts → Apart V) :
    List.Forall₂ (Fit (sampleHeap V)) (ts.map sampleArg) ts := by
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  have ints : There (sampleHeap V) ⟨0⟩ := ⟨_, _, rfl, Storable.project_inject _⟩
  intro t h
  rcases known t h with rfl | rfl | rfl
  · trivial
  · exact ints
  · exact ⟨apart h, _, ⟨_, rfl, Storable.project_inject _⟩, by simpa using ints⟩

/-- What was there is still there, perhaps longer. -/
structure Grows (H K : Heap V) : Prop where
  ints : ∀ r, There H r → There K r
  rows : ∀ r, RowsThere H r → RowsThere K r

theorem Grows.refl (H : Heap V) : Grows H H := ⟨fun _ h => h, fun _ h => h⟩
theorem Grows.trans {H K L : Heap V} (a : Grows H K) (b : Grows K L) : Grows H L :=
  ⟨fun r h => b.ints r (a.ints r h), fun r h => b.rows r (a.rows r h)⟩

theorem Fit.grows {H K : Heap V} (g : Grows H K) {a : Arg} {t : Ty} (h : Fit H a t) : Fit K a t := by
  cases a <;> cases t <;> simp only [Fit] at h ⊢
  · exact g.ints _ h
  · exact g.rows _ h

/-- The exceptions of the fragment; the one of a `misuse` or of a missing cell is none of them. -/
def Allowed (e : PyException) : Prop := ∃ m, e = .Raise "IndexError" m ∨ e = .Raise "ValueError" m

def Good {α : Type} (H : Heap V) (P : Heap V → α → Prop) (m : HeapM V α) : Prop :=
  match runFrom m H with
  | (.ok a, K) => Grows H K ∧ P K a
  | (.error e, K) => Grows H K ∧ Allowed e

variable {H K : Heap V} {α β : Type}

theorem Good.bind {P : Heap V → α → Prop} {Q : Heap V → β → Prop} {m : HeapM V α} {f : α → HeapM V β}
    (hm : Good H P m) (hf : ∀ K a, Grows H K → P K a → Good K Q (f a)) : Good H Q (m >>= f) := by
  unfold Good at hm ⊢
  rcases e : runFrom m H with ⟨x | a, K⟩ <;> rw [e] at hm
  · rw [runFrom_error e]; exact hm
  · rw [runFrom_bind e]
    have h := hf K a hm.1 hm.2
    unfold Good at h
    rcases e' : runFrom (f a) K with ⟨x | b, L⟩ <;> rw [e'] at h <;> exact ⟨hm.1.trans h.1, h.2⟩

theorem good_pure {P : Heap V → α → Prop} {a : α} (h : P H a) : Good H P (pure a) := ⟨.refl H, h⟩

theorem good_throw {P : Heap V → α → Prop} {e : PyException} (h : Allowed e) : Good H P (throw e) := ⟨.refl H, h⟩

theorem good_read {γ : Type} [Storable V γ] {r : Ref γ} {c : γ} (h : Cell H r c) {P : Heap V → γ → Prop}
    (hp : P H c) : Good H P (readRef r) := by
  unfold Good; rw [read_cell h]; exact ⟨.refl H, hp⟩

theorem good_alloc (xs : List Int) : Good H There (alloc xs : HeapM V _) := by
  have old {q : Nat} {v : V} (h : H.store q = some v) : q ≠ H.next := by
    rintro rfl; rw [H.wf _ (Nat.le_refl _)] at h; simp at h
  have ints : ∀ r, There H r → There (⟨Store.update H.store H.next (Storable.inject xs), H.next + 1, wf_alloc H _⟩ : Heap V) r := by
    rintro r ⟨ys, v, hv, hp⟩
    exact ⟨ys, v, by simp [Store.update, old hv, hv], hp⟩
  refine ⟨⟨ints, ?_⟩, xs, Storable.inject xs, by simp [Store.update], Storable.project_inject xs⟩
  rintro r ⟨ap, rs, ⟨v, hv, hp⟩, all⟩
  exact ⟨ap, rs, ⟨v, by simp [Store.update, old hv, hv], hp⟩, fun q hq => ints q (all q hq)⟩

theorem good_push {r : Ref (List Int)} (h : There H r) (n : Int) :
    Good H (fun _ _ => True) (modifyRef r (· ++ [n]) : HeapM V _) := by
  obtain ⟨xs, w, hw, hx⟩ := h
  have ints : ∀ q, There H q → There (⟨Store.update H.store r.addr (Storable.inject (xs ++ [n])),
      max H.next (r.addr + 1), wf_write H _ _⟩ : Heap V) q := by
    rintro q ⟨ys, v, hv, hp⟩
    by_cases e : q.addr = r.addr
    · exact ⟨xs ++ [n], _, by simp [Store.update, e], Storable.project_inject _⟩
    · exact ⟨ys, v, by simp [Store.update, e, hv], hp⟩
  have run : runFrom (modifyRef r (· ++ [n]) : HeapM V _) H = (.ok (), ⟨Store.update H.store r.addr
      (Storable.inject (xs ++ [n])), max H.next (r.addr + 1), wf_write H _ _⟩) := by
    simp only [modifyRef]; rw [runFrom_bind (read_cell ⟨w, hw, hx⟩)]; rfl
  unfold Good; rw [run]
  refine ⟨⟨ints, ?_⟩, trivial⟩
  rintro q ⟨ap, rs, ⟨v, hv, hp⟩, all⟩
  have e : q.addr ≠ r.addr := by
    intro e
    rw [e, hw] at hv
    obtain rfl := Option.some.inj hv
    rcases ap w with h | h <;> simp_all
  exact ⟨ap, rs, ⟨v, by simp [Store.update, e, hv], hp⟩, fun q hq => ints q (all q hq)⟩

theorem good_row {r : Ref (List (Ref (List Int)))} (h : RowsThere H r) (k : Int) :
    Good H There (listRefAt r k : HeapM V _) := by
  obtain ⟨-, rs, c, all⟩ := h
  simp only [listRefAt]
  refine (good_read c (P := fun K a => K = H ∧ a = rs) ⟨rfl, rfl⟩).bind ?_
  rintro K a - ⟨rfl, rfl⟩
  generalize (if k < 0 then k + (a.length : Int) else k) = j
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte]
    exact good_throw ⟨_, .inl rfl⟩
  · simp only [hj, ↓reduceIte]
    cases e : a[j.toNat]? with
    | none => exact good_throw ⟨_, .inl rfl⟩
    | some q => exact good_pure (all q (List.mem_of_getElem? e))

/-- The meaning keeps the types of `fn`, when it is given arguments of the types of its parameters. -/
def Meaning.Good (m : Meaning V) (fn : Fn) : Prop :=
  ∀ (H : Heap V) (args : List Arg), List.Forall₂ (Fit H) args fn.params →
    match fn.exit.res with
    | .int => Calls.Good H (fun _ _ => True) (m.int args)
    | .ref => Calls.Good H There (m.ref args)
    | .none => Calls.Good H (fun _ _ => True) (m.unit args)

/-- What the check knows of the names is true on the heap. -/
structure Holds (H : Heap V) (k : Known) (r : REnv) (w : WEnv) : Prop where
  refs : ∀ x ∈ k.refs, There H (r x)
  rows : ∀ x ∈ k.rows, RowsThere H (w x)

theorem Holds.grows {k : Known} {r : REnv} {w : WEnv} (h : Holds H k r w) (g : Grows H K) : Holds K k r w :=
  ⟨fun x hx => g.ints _ (h.refs x hx), fun x hx => g.rows _ (h.rows x hx)⟩

theorem forall₂_grows (g : Grows H K) {as : List Arg} {ts : List Ty} (h : List.Forall₂ (Fit H) as ts) :
    List.Forall₂ (Fit K) as ts := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.grows g) ih

variable {T : Table V} {k : Known} (hT : ∀ f g, k.fn? f = some g → (T f).Good g)
include hT

theorem term_good (e : Env) (r : REnv) (w : WEnv) (a : Term) : ∀ H : Heap V, Holds H k r w →
    (a.isInt k = true → Good H (fun _ _ => True) (a.runInt T e r w)) ∧
    (a.isRef k = true → Good H There (a.runRef T e r w)) ∧
    (∀ ts, a.fits k ts = true → Good H (fun K as => List.Forall₂ (Fit K) as ts) (a.runArgs T e r w)) ∧
    (a.areInts k = true → Good H (fun _ _ => True) (a.runInts T e r w)) := by
  induction a with
  | lit n => intro H h; simp [Term.isInt, Term.isRef, Term.fits, Term.areInts, Term.runInt, good_pure]
  | var x =>
    intro H h
    refine ⟨fun _ => good_pure trivial, fun hx => good_pure (h.refs x (by simpa [Term.isRef] using hx)), ?_, ?_⟩ <;>
      simp [Term.fits, Term.areInts]
  | neg a ih =>
    intro H h
    refine ⟨fun ht => ?_, ?_, ?_, ?_⟩
    · simp only [Term.isInt] at ht
      exact ((ih H h).1 ht).bind fun _ _ _ _ => good_pure trivial
    all_goals simp [Term.isRef, Term.fits, Term.areInts]
  | bin o a b iha ihb =>
    intro H h
    refine ⟨fun ht => ?_, ?_, ?_, ?_⟩
    · simp only [Term.isInt, Bool.and_eq_true] at ht
      exact ((iha H h).1 ht.1).bind fun K _ g _ => ((ihb K (h.grows g)).1 ht.2).bind fun _ _ _ _ => good_pure trivial
    all_goals simp [Term.isRef, Term.fits, Term.areInts]
  | len a ih =>
    intro H h
    refine ⟨fun ht => ?_, ?_, ?_, ?_⟩
    · simp only [Term.isInt] at ht
      refine ((ih H h).2.1 ht).bind fun K c _ hc => ?_
      obtain ⟨xs, hx⟩ := hc
      exact (good_read hx (P := fun _ _ => True) trivial).bind fun _ _ _ _ => good_pure trivial
    all_goals simp [Term.isRef, Term.fits, Term.areInts]
  | rowCount x =>
    intro H h
    refine ⟨fun ht => ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, rs, hr, -⟩ := h.rows x (by simpa [Term.isInt] using ht)
      exact (good_read hr (P := fun _ _ => True) trivial).bind fun _ _ _ _ => good_pure trivial
    all_goals simp [Term.isRef, Term.fits, Term.areInts]
  | item a i iha ihi =>
    intro H h
    refine ⟨fun ht => ?_, ?_, ?_, ?_⟩
    · simp only [Term.isInt, Bool.and_eq_true] at ht
      refine ((iha H h).2.1 ht.1).bind fun K c g hc => ?_
      refine ((ihi K (h.grows g)).1 ht.2).bind fun L n g' _ => ?_
      obtain ⟨xs, hx⟩ := g'.ints _ hc
      refine (good_read hx (P := fun _ _ => True) trivial).bind fun M ys _ _ => ?_
      split
      · exact good_pure trivial
      · exact good_throw ⟨_, .inl rfl⟩
    all_goals simp [Term.isRef, Term.fits, Term.areInts]
  | row x i ih =>
    intro H h
    refine ⟨?_, fun ht => ?_, ?_, ?_⟩
    · simp [Term.isInt]
    · simp only [Term.isRef, Bool.and_eq_true] at ht
      exact ((ih H h).1 ht.2).bind fun K n g _ => good_row (g.rows _ (h.rows x (by simpa using ht.1))) n
    all_goals simp [Term.fits, Term.areInts]
  | new as ih =>
    intro H h
    refine ⟨?_, fun ht => ?_, ?_, ?_⟩
    · simp [Term.isInt]
    · simp only [Term.isRef] at ht
      exact ((ih H h).2.2.2 ht).bind fun K xs _ _ => good_alloc xs
    all_goals simp [Term.fits, Term.areInts]
  | call f as ih =>
    intro H h
    refine ⟨fun ht => ?_, fun ht => ?_, ?_, ?_⟩
    · simp only [Term.isInt] at ht
      split at ht
      · next g hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        refine ((ih H h).2.2.1 _ ht.2).bind fun K vs _ hv => ?_
        have := hT f g hg K vs hv
        rw [ht.1] at this; exact this
      · simp at ht
    · simp only [Term.isRef] at ht
      split at ht
      · next g hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        refine ((ih H h).2.2.1 _ ht.2).bind fun K vs _ hv => ?_
        have := hT f g hg K vs hv
        rw [ht.1] at this; exact this
      · simp at ht
    all_goals simp [Term.fits, Term.areInts]
  | nil =>
    intro H h
    refine ⟨?_, ?_, fun ts ht => ?_, fun _ => good_pure trivial⟩
    · simp [Term.isInt]
    · simp [Term.isRef]
    · cases ts with
      | nil => exact good_pure .nil
      | cons t ts => simp [Term.fits] at ht
  | int a rest iha ihr =>
    intro H h
    refine ⟨?_, ?_, fun ts ht => ?_, fun ht => ?_⟩
    · simp [Term.isInt]
    · simp [Term.isRef]
    · match ts, ht with
      | .int :: ts, ht =>
        simp only [Term.fits, Bool.and_eq_true] at ht
        refine ((iha H h).1 ht.1).bind fun K v g _ => ((ihr K (h.grows g)).2.2.1 ts ht.2).bind fun L vs _ hv => ?_
        exact good_pure (.cons trivial hv)
      | [], ht | .ints :: _, ht | .rows :: _, ht => simp [Term.fits] at ht
    · simp only [Term.areInts, Bool.and_eq_true] at ht
      exact ((iha H h).1 ht.1).bind fun K v g _ => ((ihr K (h.grows g)).2.2.2 ht.2).bind fun _ _ _ _ => good_pure trivial
  | ref a rest iha ihr =>
    intro H h
    refine ⟨?_, ?_, fun ts ht => ?_, ?_⟩
    · simp [Term.isInt]
    · simp [Term.isRef]
    · match ts, ht with
      | .ints :: ts, ht =>
        simp only [Term.fits, Bool.and_eq_true] at ht
        refine ((iha H h).2.1 ht.1).bind fun K v g hc => ((ihr K (h.grows g)).2.2.1 ts ht.2).bind fun L vs g' hv => ?_
        exact good_pure (.cons (g'.ints _ hc) hv)
      | [], ht | .int :: _, ht | .rows :: _, ht => simp [Term.fits] at ht
    · simp [Term.areInts]
  | rows x rest ihr =>
    intro H h
    refine ⟨?_, ?_, fun ts ht => ?_, ?_⟩
    · simp [Term.isInt]
    · simp [Term.isRef]
    · match ts, ht with
      | .rows :: ts, ht =>
        simp only [Term.fits, Bool.and_eq_true] at ht
        refine ((ihr H h).2.2.1 ts ht.2).bind fun L vs g' hv => ?_
        exact good_pure (.cons (g'.rows _ (h.rows x (by simpa using ht.1))) hv)
      | [], ht | .int :: _, ht | .ints :: _, ht => simp [Term.fits] at ht
    · simp [Term.areInts]
omit hT

theorem steps_good {γ : Type} {P : Heap V → γ → Prop} {w : WEnv} {last : Env → REnv → HeapM V γ} {exit : Exit}
    (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] fns).fn? f = some g → (T f).Good g)
    (hl : ∀ (k : Known) (H : Heap V) e r, k.fns = fns → Holds H k r w → exit.typed k = true → Good H P (last e r)) :
    ∀ (body : List Step), (body.all fun | .each .. => false | _ => true) = true →
      ∀ (k : Known) (H : Heap V) (e : Env) (r : REnv), k.fns = fns → Holds H k r w →
        typedSteps exit body k = true → Good H P (steps T w last body e r) := by
  intro body
  induction body with
  | nil => intro _ k H e r hk h ht; exact hl k H e r hk h ht
  | cons s rest ih =>
    intro hp k H e r hk h ht
    simp only [List.all_cons, Bool.and_eq_true] at hp
    replace ih := ih hp.2
    have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
      intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
    have t := fun a => term_good hT' e r w a H h
    cases s with
    | each i src body => simp at hp
    | set x a =>
      simp only [typedSteps, Bool.and_eq_true] at ht
      exact ((t a).1 ht.1.1.1).bind fun K v g _ => ih { k with ints := x :: k.ints } K _ r hk ⟨(h.grows g).refs, (h.grows g).rows⟩ ht.2
    | bind x a =>
      simp only [typedSteps, Bool.and_eq_true] at ht
      refine ((t a).2.1 ht.1.1.1).bind fun K v g hv => ih { k with refs := x :: k.refs } K _ _ hk ⟨fun y hy => ?_, (h.grows g).rows⟩ ht.2
      by_cases e : y = x
      · simpa [Lists.REnv.set, e] using hv
      · simpa [Lists.REnv.set, e] using (h.grows g).refs y ((List.mem_cons.mp hy).resolve_left e)
    | push xs a =>
      simp only [typedSteps, Bool.and_eq_true] at ht
      refine ((t xs).2.1 ht.1.1).bind fun K c g hc => ?_
      refine ((term_good hT' e r w a K (h.grows g)).1 ht.1.2).bind fun L v g' _ => ?_
      exact (good_push (g'.ints _ hc) v).bind fun M _ g'' _ => ih k M e r hk (((h.grows g).grows g').grows g'') ht.2
    | run res f as =>
      simp only [typedSteps, Bool.and_eq_true] at ht
      obtain ⟨hf, ht⟩ := ht
      split at hf
      · next g hg =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hf
        have key := fun K vs => hT' f g hg K vs
        rw [hf.1] at key
        cases res <;> refine ((t as).2.2.1 _ hf.2).bind fun K vs g' hv => ?_ <;>
          exact (key K vs hv).bind fun L _ g'' _ => ih k L e r hk ((h.grows g').grows g'') ht
      · simp at hf

theorem slot_fit {H : Heap V} {args : List Arg} {ts : List Ty} (h : List.Forall₂ (Fit H) args ts) {x : Nat} {t : Ty}
    (hx : x ∈ Lists.slots t ts) : ∃ a, args[x]? = some a ∧ Fit H a t := by
  replace hx : ts[x]? = some t := by simpa [Lists.slots] using (List.mem_filter.mp hx).2
  induction h generalizing x with
  | nil => simp at hx
  | cons a _ ih =>
    cases x with
    | zero => obtain rfl : _ = t := by simpa using hx
              exact ⟨_, rfl, a⟩
    | succ x => simpa using ih (by simpa using hx)

/-- One function, whatever does the work of those that it calls. -/
theorem fn_good (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] fns).fn? f = some g → (T f).Good g) (fn : Fn)
    (hp : fn.plain = true) (ht : fn.typed fns = true) : (fn.meaning T).Good fn := by
  intro H args hargs
  have start : Holds H ⟨Lists.slots .int fn.params, Lists.slots .ints fn.params, Lists.slots .rows fn.params, fns⟩
      (argRefs args) (argRows args) := by
    constructor <;> intro x hx <;> obtain ⟨a, ha, hf⟩ := slot_fit hargs hx <;> cases a <;> simp only [Fit] at hf
    · simpa [argRefs, ha] using hf
    · simpa [argRows, ha] using hf
  have hT' : ∀ k : Known, k.fns = fns → ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro k hk f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Fn.typed, hp, ↓reduceIte] at ht
  cases hx : fn.exit with
  | int a =>
    rw [hx] at ht
    simp only [Exit.res, Fn.meaning, hx]
    exact steps_good (exit := .int a) fns hT (fun k H e r hk h ht => (term_good (hT' k hk) e r _ a H h).1 (by simpa only [Exit.typed] using ht)) fn.body hp _ H _ _ rfl start ht
  | ref a =>
    rw [hx] at ht
    simp only [Exit.res, Fn.meaning, hx]
    exact steps_good (exit := .ref a) fns hT (fun k H e r hk h ht => (term_good (hT' k hk) e r _ a H h).2.1 (by simpa only [Exit.typed] using ht)) fn.body hp _ H _ _ rfl start ht
  | none =>
    rw [hx] at ht
    simp only [Exit.res, Fn.meaning, hx]
    exact steps_good fns hT (fun k H e r _ _ _ => good_pure trivial) fn.body hp _ H _ _ rfl start ht
  | raise m =>
    rw [hx] at ht
    simp only [Exit.res, Fn.meaning, hx]
    exact steps_good fns hT (fun k H e r _ _ _ => good_throw ⟨m, .inr rfl⟩) fn.body hp _ H _ _ rfl start ht

theorem table_good : ∀ (fns : List Fn), typed fns = true →
    ∀ f g, (Known.mk [] [] [] fns).fn? f = some g → (table (V := V) fns f).Good g
  | [], _, f, g, h => by simp [Known.fn?] at h
  | fn :: before, ht, f, g, h => by
    simp only [typed, Bool.and_eq_true] at ht
    have ih := table_good before ht.2
    simp only [Known.fn?, List.length_cons] at h
    split at h
    on_goal 2 => simp at h
    next lt =>
    by_cases e : f = before.length
    · subst e
      obtain ⟨rfl, hp⟩ : fn = g ∧ fn.plain = true := by simpa [Option.filter, and_comm] using h
      simpa only [table, ↓reduceIte] using fn_good before ih fn hp ht.1
    · have lt' : f < before.length := by omega
      simp only [table, e, ↓reduceIte]
      refine ih f g ?_
      rw [show before.length + 1 - 1 - f = (before.length - 1 - f) + 1 by omega] at h
      simpa [Known.fn?, lt'] using h

open Classical in
/-- As `m`, but a call with an argument that is not of the type of its parameter is a `misuse`. -/
noncomputable def guard (fn : Fn) (m : Meaning V) : Meaning V where
  int as := do if List.Forall₂ (Fit (← get)) as fn.params then m.int as else misuse
  ref as := do if List.Forall₂ (Fit (← get)) as fn.params then m.ref as else misuse
  unit as := do if List.Forall₂ (Fit (← get)) as fn.params then m.unit as else misuse

theorem guard_good {m : Meaning V} {fn : Fn} (h : m.Good fn) : (guard fn m).Good fn := by
  intro H args ok
  have := h H args ok
  have look {γ : Type} (f : Heap V → HeapM V γ) : runFrom (get >>= f) H = runFrom (f H) H := rfl
  revert this
  cases fn.exit.res <;> intro this <;> unfold Calls.Good at this ⊢ <;>
    (simp only [guard]; rw [look]; simpa only [ok, ↓reduceIte] using this)

open Classical in
/-- No inner call is made with an argument that has not the type of its parameter: with every function of the file guarded,
a function that is given what it declares never ends with a `misuse`. One with a loop makes no inner call. -/
theorem inner_arguments {before : List Fn} {fn : Fn} (hp : fn.plain = true) (ht : typed (fn :: before) = true) :
    (fn.meaning (V := V) fun f => match (Known.mk [] [] [] before).fn? f with
      | some g => guard g (table before f) | none => table before f).Good fn := by
  simp only [typed, Bool.and_eq_true] at ht
  refine fn_good before (fun f g hg => ?_) fn hp ht.1
  simp only [hg]
  exact guard_good (table_good before ht.2 f g hg)

theorem misuse_not_allowed : ¬ Allowed (.Raise "TypeError" "argument outside of the declared types") := by
  rintro ⟨m, h | h⟩ <;> injection h with h <;> exact absurd h (by decide)
end

/-! ## What a loop does

Nothing in the logic says what a loop without end gives: these theorems are on each turn, and on a loop whose body
leaves its list as it is, which ends. -/

section
variable {V : Type} [Storable V (List Int)]

/-- The order that the unrolling of `Lean.Loop` asks for; what a loop without end is in it is of no use here. -/
noncomputable local instance : Lean.Order.MonadTail (HeapM V) where
  instCCPO β := inferInstanceAs (Lean.Order.CCPO (Heap V →
    Lean.Order.FlatOrder (α := EStateM.Result PyException (Heap V) β) (b := .error (.Raise "" "") ⟨fun _ => none, 0, fun _ _ => rfl⟩)))
  bind_mono_right {α β a f g} _ h := by
    intro H
    change Lean.Order.FlatOrder.rel (b := .error (.Raise "" "") ⟨fun _ => none, 0, fun _ _ => rfl⟩)
      (EStateM.bind a f H) (EStateM.bind a g H)
    unfold EStateM.bind
    rcases a H with ⟨x, K⟩ | ⟨e, K⟩
    · exact h x K
    · exact .refl

variable {c : Ref (List Int)} {body : Int → HeapM V Unit} {xs : List Int} {n : Nat} {H K : Heap V}

theorem turns_unroll (c : Ref (List Int)) (body : Int → HeapM V Unit) (n : Nat) :
    turnsFrom c body n = readRef c >>= fun xs => match xs[n]? with
      | none => pure n
      | some x => body x >>= fun _ => turnsFrom c body (n + 1) := by
  have u := Lean.Loop.forIn_eq_of_monadTail (m := HeapM V) (l := Lean.Loop.mk) (b := n) (f := fun _ n => do
    match (← readRef c)[n]? with
    | none => return .done n
    | some x => do
      body x
      return .yield (n + 1))
  refine Eq.trans u ?_
  rw [bind_assoc]
  refine bind_congr fun xs => ?_
  cases xs[n]? with
  | none => simp
  | some x => simp only [bind_assoc, pure_bind]; rfl

/-- The list, as it is now, has no item `n`: the loop is over. -/
theorem turns_done (h : Cell H c xs) (hn : xs[n]? = none) : runFrom (turnsFrom c body n) H = (.ok n, H) := by
  rw [turns_unroll, runFrom_bind (read_cell h), hn]; rfl

/-- It has one: the body runs with it, and the loop goes on with the list as the body leaves it. -/
theorem turns_next {x : Int} (h : Cell H c xs) (hn : xs[n]? = some x) :
    runFrom (turnsFrom c body n) H = runFrom (body x >>= fun _ => turnsFrom c body (n + 1)) H := by
  rw [turns_unroll, runFrom_bind (read_cell h), hn]

/-- When the body leaves the list of the loop as it is, each item has its turn, in order, and the loop ends. -/
theorem turns_fixed (same : ∀ (H K : Heap V) x, Cell H c xs → runFrom (body x) H = (.ok (), K) → Cell K c xs) :
    ∀ (n : Nat) (H : Heap V), n ≤ xs.length → Cell H c xs →
      runFrom (turnsFrom c body n) H = runFrom ((xs.drop n).forM body >>= fun _ => pure xs.length) H := by
  intro n H hn h
  induction k : xs.length - n generalizing n H with
  | zero =>
    obtain rfl : n = xs.length := by omega
    rw [turns_done h (by simp)]; simp; rfl
  | succ k ih =>
    have lt : n < xs.length := by omega
    rw [turns_next h (List.getElem?_eq_getElem lt), List.drop_eq_getElem_cons lt]
    rw [List.forM_eq_forM, List.forM_cons, bind_assoc]
    rcases e : runFrom (body xs[n]) H with ⟨y | y, K⟩
    · rw [runFrom_error e, runFrom_error e]
    · rw [runFrom_bind e, runFrom_bind e]
      exact ih (n + 1) K (by omega) (same H K _ h e) (by omega)
end

/-! ## The emitted definitions -/

/-- The emitted loop over a list: the item of each turn is read then. -/
theorem iterSizeM_eq {V : Type} [Storable V (List Int)] (r : Ref (List Int)) :
    (iterSizeM r : HeapM V Nat) = readRef r >>= fun xs => pure xs.length := rfl
theorem iterStepM_eq {V : Type} [Storable V (List Int)] (r : Ref (List Int)) (s n : Nat) :
    (iterStepM r s n : HeapM V (Option Int)) = readRef r >>= fun xs => pure xs[n]? := rfl

/-- The cells of a program that has none. -/
def Blank : Type := List Int
instance : Storable Blank (List Int) := ⟨id, some, fun _ => rfl⟩

theorem toString_text (s : String) : toString s = s := rfl

/-- One normal form for both sides; `*` has what is known of the functions that are called. -/
macro "calls_simp" : tactic => `(tactic| simp only [Fn.meaning, steps, pushes, turnsFrom, iterSizeM_eq,
  iterStepM_eq, Exit.runInt, Exit.runRef, Exit.runUnit,
  Term.runInt, Term.runRef, Term.runArgs, Term.runInts, argRows, Lists.argInts, Lists.argRefs, Op.eval, Env.set_apply,
  Lists.REnv.set, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
  zero_ne_one, one_ne_zero, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, readRefM_eq, modifyRefM_eq,
  listRefAtM_eq, Lists.allocM_eq, Lists.getItemM_eq, Lists.throw_bind, pyLen_list, pyAppend_eq, Strict.pyAdd_int,
  Strict.pySub_int, Strict.pyMul_int, bind_assoc, pure_bind, bind_pure, bind_pure_unit, Lists.ite_bind, toString_text, *])

end PastaLean.Strict.Calls
