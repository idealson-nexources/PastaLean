import PastaLean.PyVerify.Strict.Blocks

/-!
# What the check of `Blocks` gives

`table_good`: from arguments of the declared types, a function of a file that passes `typed`, and has no loop over a list
that may change, ends: with a result of its type, an `IndexError`, a `ValueError`, a `ZeroDivisionError` or the `OverflowError` of `pop`;
never with a `misuse`. `inner_arguments`: no inner call is made with an argument of another type.

All is said for a set `F` of frozen cells, those that no argument leads to: they are as before. So a function that is
given integers only changes nothing that was there, and a body that is `quiet` neither: `kept_is_live` is then that a loop over the
items of a list before the first turn does what the loop of Python does, which asks for them at each turn.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PastaLean.Strict.Blocks
open Lists (REnv Inside nth indexErrorAt argInts argRefs counted)
open Calls (WEnv argRows Apart)

section
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))] [Storable V (List Bool)]

/-- The reference leads to a list of integers, which is not frozen unless `q`: then nothing is written through it. -/
def There (F : Nat → Prop) (q : Bool) (H : Heap V) (r : Ref (List Int)) : Prop :=
  (∃ xs : List Int, Cell H r xs) ∧ (q = true ∨ ¬F r.addr)

def RowsThere (F : Nat → Prop) (q : Bool) (H : Heap V) (r : Ref (List (Ref (List Int)))) : Prop :=
  Apart V ∧ ∃ rs, Cell H r rs ∧ ∀ c ∈ rs, There F q H c

/-- A cell of truth values is one of nothing else: then no write through a list of another kind reaches it. -/
def FlagsApart (V : Type) [Storable V (List Int)] [Storable V (List (Ref (List Int)))] [Storable V (List Bool)] : Prop :=
  ∀ v : V, (Storable.project v : Option (List Bool)) = none ∨
    ((Storable.project v : Option (List Int)) = none ∧ (Storable.project v : Option (List (Ref (List Int)))) = none)

/-- The same for a list of truth values. -/
def FlagsThere (F : Nat → Prop) (q : Bool) (H : Heap V) (r : Ref (List Bool)) : Prop :=
  FlagsApart V ∧ (∃ bs : List Bool, Cell H r bs) ∧ (q = true ∨ ¬F r.addr)

def Fit (F : Nat → Prop) (q : Bool) (H : Heap V) : Arg → Ty → Prop
  | .int _, .int => True
  | .ints r, .ints => There F q H r
  | .rows r, .rows => RowsThere F q H r
  | .flag _, .bool => True
  | .flags r, .flags => FlagsThere F q H r
  | _, _ => False

/-- Arguments that fit, of two kinds of lists, are at different addresses. -/
theorem Fit.flags_ints {F : Nat → Prop} {p q : Bool} {H : Heap V} {r : Ref (List Bool)} {s : Ref (List Int)}
    (x : Fit F p H (.flags r) .flags) (y : Fit F q H (.ints s) .ints) : r.addr ≠ s.addr :=
  let ⟨apart, ⟨_, hr⟩, _⟩ := x
  let ⟨⟨_, hs⟩, _⟩ := y
  Calls.Cell.different (fun v => (apart v).imp_right (·.1)) hr hs
theorem Fit.flags_rows {F : Nat → Prop} {p q : Bool} {H : Heap V} {r : Ref (List Bool)} {s : Ref (List (Ref (List Int)))}
    (x : Fit F p H (.flags r) .flags) (y : Fit F q H (.rows s) .rows) : r.addr ≠ s.addr :=
  let ⟨apart, ⟨_, hr⟩, _⟩ := x
  let ⟨_, _, hs, _⟩ := y
  Calls.Cell.different (fun v => (apart v).imp_right (·.2)) hr hs
theorem Fit.ints_rows {F : Nat → Prop} {p q : Bool} {H : Heap V} {r : Ref (List Int)} {s : Ref (List (Ref (List Int)))}
    (x : Fit F p H (.ints r) .ints) (y : Fit F q H (.rows s) .rows) : r.addr ≠ s.addr :=
  let ⟨⟨_, hr⟩, _⟩ := x
  let ⟨apart, _, hs, _⟩ := y
  Calls.Cell.different apart hr hs
/-- Nor is the address of one that of an item of the other. -/
theorem Fit.flags_item {F : Nat → Prop} {p q : Bool} {H : Heap V} {r : Ref (List Bool)} {s : Ref (List (Ref (List Int)))} {rs : List (Ref (List Int))}
    (x : Fit F p H (.flags r) .flags) (y : Fit F q H (.rows s) .rows) (hs : Cell H s rs) : ∀ c ∈ rs, r.addr ≠ c.addr := by
  obtain ⟨apart, ⟨_, hr⟩, _⟩ := x
  obtain ⟨_, ts, ht, all⟩ := y
  obtain ⟨v, hv, pv⟩ := hs
  obtain ⟨w, hw, pw⟩ := ht
  rw [hv] at hw
  obtain rfl := Option.some.inj hw
  obtain rfl := Option.some.inj (pv.symm.trans pw)
  exact fun c hc => have ⟨⟨_, h⟩, _⟩ := all c hc; Calls.Cell.different (fun v => (apart v).imp_right (·.1)) hr h
theorem Fit.rows_item {F : Nat → Prop} {p q : Bool} {H : Heap V} {r s : Ref (List (Ref (List Int)))} {rs : List (Ref (List Int))}
    (x : Fit F p H (.rows r) .rows) (y : Fit F q H (.rows s) .rows) (hs : Cell H s rs) : ∀ c ∈ rs, r.addr ≠ c.addr := by
  obtain ⟨apart, _, hr, _⟩ := x
  obtain ⟨_, ts, ht, all⟩ := y
  obtain ⟨v, hv, pv⟩ := hs
  obtain ⟨w, hw, pw⟩ := ht
  rw [hv] at hw
  obtain rfl := Option.some.inj hw
  obtain rfl := Option.some.inj (pv.symm.trans pw)
  exact fun c hc => have ⟨⟨_, h⟩, _⟩ := all c hc; (Calls.Cell.different apart h hr).symm

/-- The heap that shows that the premises can hold together: a list of integers, a list that has it as its item, and a list of truth values. -/
def sampleHeap (V : Type) [Storable V (List Int)] [Storable V (List (Ref (List Int)))] [Storable V (List Bool)] : Heap V where
  store := fun | 0 => some (Storable.inject [(5 : Int)]) | 1 => some (Storable.inject [(⟨0⟩ : Ref (List Int))]) | 2 => some (Storable.inject [true]) | _ => none
  next := 3
  wf := fun | 0, h | 1, h | 2, h => by omega | _ + 3, _ => rfl

theorem premises_hold (ts : List Ty) (apart : .rows ∈ ts → Apart V) (flags : .flags ∈ ts → FlagsApart V) :
    List.Forall₂ (Fit (fun _ => False) false (sampleHeap V)) (ts.map Calls.sampleArg) ts := by
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  have ints : There (fun _ => False) false (sampleHeap V) ⟨0⟩ := ⟨⟨_, _, rfl, Storable.project_inject _⟩, .inr id⟩
  intro t h
  cases t
  · trivial
  · exact ints
  · exact ⟨apart h, _, ⟨_, rfl, Storable.project_inject _⟩, by simpa using ints⟩
  · trivial
  · exact ⟨flags h, ⟨_, _, rfl, Storable.project_inject _⟩, .inr id⟩

/-- What was there is still there, and as it was if it is frozen. -/
structure Grows (F : Nat → Prop) (H K : Heap V) : Prop where
  ints : ∀ r, (∃ xs : List Int, Cell H r xs) → ∃ xs : List Int, Cell K r xs
  rows : Apart V → ∀ r (rs : List (Ref (List Int))), Cell H r rs → Cell K r rs
  next : H.next ≤ K.next
  same : ∀ a, F a → K.store a = H.store a
  flags : FlagsApart V → ∀ r, (∃ bs : List Bool, Cell H r bs) → ∃ bs : List Bool, Cell K r bs

variable {F : Nat → Prop} {q : Bool} {H K L : Heap V} {α β : Type}

theorem Grows.refl (H : Heap V) : Grows F H H := ⟨fun _ h => h, fun _ _ _ h => h, Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h⟩
theorem Grows.trans (a : Grows F H K) (b : Grows F K L) : Grows F H L :=
  ⟨fun r h => b.ints r (a.ints r h), fun p r rs h => b.rows p r rs (a.rows p r rs h), Nat.le_trans a.next b.next,
    fun x hx => (b.same x hx).trans (a.same x hx), fun p r h => b.flags p r (a.flags p r h)⟩

theorem There.grows (g : Grows F H K) {r : Ref (List Int)} (h : There F q H r) : There F q K r := ⟨g.ints r h.1, h.2⟩
theorem RowsThere.grows (g : Grows F H K) {r : Ref (List (Ref (List Int)))} (h : RowsThere F q H r) : RowsThere F q K r :=
  let ⟨ap, rs, hr, all⟩ := h
  ⟨ap, rs, g.rows ap r rs hr, fun c hc => (all c hc).grows g⟩
theorem FlagsThere.grows (g : Grows F H K) {r : Ref (List Bool)} (h : FlagsThere F q H r) : FlagsThere F q K r :=
  ⟨h.1, g.flags h.1 r h.2.1, h.2.2⟩
theorem Fit.grows (g : Grows F H K) {a : Arg} {t : Ty} (h : Fit F q H a t) : Fit F q K a t := by
  cases a <;> cases t <;> simp only [Fit] at h ⊢
  · exact There.grows g h
  · exact RowsThere.grows g h
  · exact FlagsThere.grows g h
theorem There.weaken {r : Ref (List Int)} (h : There F false H r) : There F q H r := ⟨h.1, h.2.imp (by simp) id⟩

/-- The exceptions of the fragment; the one of a `misuse` or of a missing cell is none of them. -/
def Allowed (e : PyException) : Prop :=
  ∃ m, e = .Raise "IndexError" m ∨ e = .Raise "ValueError" m ∨ e = .Raise "ZeroDivisionError" m ∨ e = .Raise "OverflowError" m

/-- From a heap where the frozen cells are cells, the action ends as `P` says, or with an exception of the fragment. -/
def Good (F : Nat → Prop) (H : Heap V) (P : Heap V → α → Prop) (m : HeapM V α) : Prop :=
  (∀ a, F a → a < H.next) → match runFrom m H with
  | (.ok a, K) => Grows F H K ∧ P K a
  | (.error e, K) => Grows F H K ∧ Allowed e

theorem Good.bind {P : Heap V → α → Prop} {Q : Heap V → β → Prop} {m : HeapM V α} {f : α → HeapM V β}
    (hm : Good F H P m) (hf : ∀ K a, Grows F H K → P K a → Good F K Q (f a)) : Good F H Q (m >>= f) := by
  intro fr
  replace hm := hm fr
  rcases e : runFrom m H with ⟨x | a, K⟩ <;> rw [e] at hm
  · rw [runFrom_error e]; exact hm
  · rw [runFrom_bind e]
    have h := hf K a hm.1 hm.2 fun a ha => Nat.lt_of_lt_of_le (fr a ha) hm.1.next
    rcases e' : runFrom (f a) K with ⟨x | b, L⟩ <;> rw [e'] at h <;> exact ⟨hm.1.trans h.1, h.2⟩

theorem Good.imp {P Q : Heap V → α → Prop} {m : HeapM V α} (hm : Good F H P m) (h : ∀ K a, P K a → Q K a) : Good F H Q m := by
  intro fr
  have := hm fr
  rcases e : runFrom m H with ⟨x | a, K⟩ <;> rw [e] at this
  · exact this
  · exact ⟨this.1, h K a this.2⟩

theorem good_pure {P : Heap V → α → Prop} {a : α} (h : P H a) : Good F H P (pure a) := fun _ => ⟨.refl H, h⟩
theorem good_unit (a : α) : Good F H (fun _ _ => True) (pure a : HeapM V α) := good_pure trivial
theorem good_throw {P : Heap V → α → Prop} {e : PyException} (h : Allowed e) : Good F H P (throw e) := fun _ => ⟨.refl H, h⟩
theorem good_index {P : Heap V → α → Prop} (m : String) : Good F H P (throw (.Raise "IndexError" m)) := good_throw ⟨m, .inl rfl⟩
theorem good_zero {P : Heap V → α → Prop} (m : String) : Good F H P (throw (.Raise "ZeroDivisionError" m)) :=
  good_throw ⟨m, .inr (.inr (.inl rfl))⟩

theorem good_read {γ : Type} [Storable V γ] {r : Ref γ} {c : γ} (h : Cell H r c) :
    Good F H (fun K a => K = H ∧ a = c) (readRef r) := by
  intro _; rw [read_cell h]; exact ⟨.refl H, rfl, rfl⟩

theorem good_alloc (xs : List Int) : Good F H (There F q) (alloc xs : HeapM V _) := by
  intro fr
  have old {a : Nat} {v : V} (h : H.store a = some v) : a ≠ H.next := by
    rintro rfl; rw [H.wf _ (Nat.le_refl _)] at h; simp at h
  refine ⟨⟨?_, ?_, Nat.le_succ _, fun a ha => ?_, ?_⟩, ⟨xs, Storable.inject xs, by simp [Store.update], Storable.project_inject xs⟩,
    .inr fun h => absurd (fr _ h) (Nat.lt_irrefl _)⟩
  · rintro r ⟨ys, v, hv, hp⟩
    exact ⟨ys, v, by simp [Store.update, old hv, hv], hp⟩
  · rintro _ r rs ⟨v, hv, hp⟩
    exact ⟨v, by simp [Store.update, old hv, hv], hp⟩
  · simp [Store.update, Nat.ne_of_lt (fr a ha)]
  · rintro _ r ⟨ys, v, hv, hp⟩
    exact ⟨ys, v, by simp [Store.update, old hv, hv], hp⟩

theorem good_write {r : Ref (List Int)} (h : There F false H r) (ys : List Int) :
    Good F H (fun _ _ => True) (writeRef r ys : HeapM V _) := by
  intro _
  obtain ⟨⟨xs, w, hw, hx⟩, free⟩ := h
  refine ⟨⟨?_, ?_, Nat.le_max_left _ _, fun a ha => ?_, ?_⟩, trivial⟩
  · rintro c ⟨zs, v, hv, hp⟩
    by_cases e : c.addr = r.addr
    · exact ⟨ys, _, by simp [Store.update, e], Storable.project_inject _⟩
    · exact ⟨zs, v, by simp [Store.update, e, hv], hp⟩
  · rintro ap c rs ⟨v, hv, hp⟩
    have e : c.addr ≠ r.addr := by
      intro e
      rw [e, hw] at hv
      obtain rfl := Option.some.inj hv
      rcases ap w with h | h <;> simp_all
    exact ⟨v, by simp [Store.update, e, hv], hp⟩
  · have e : a ≠ r.addr := fun e => by simp [← e, ha] at free
    simp [Store.update, e]
  · rintro ap c ⟨zs, v, hv, hp⟩
    have e : c.addr ≠ r.addr := by
      intro e
      rw [e, hw] at hv
      obtain rfl := Option.some.inj hv
      rcases ap w with h | h <;> simp_all
    exact ⟨zs, v, by simp [Store.update, e, hv], hp⟩

theorem good_flagWrite {r : Ref (List Bool)} (h : FlagsThere F false H r) (ys : List Bool) :
    Good F H (fun _ _ => True) (writeRef r ys : HeapM V _) := by
  intro _
  obtain ⟨ap, ⟨xs, w, hw, hx⟩, free⟩ := h
  have other {γ : Type} [Storable V γ] (no : (Storable.project w : Option γ) = none) {c : Ref γ} {z : γ} (hc : Cell H c z) : c.addr ≠ r.addr := by
    obtain ⟨v, hv, hp⟩ := hc
    intro e
    rw [e, hw] at hv
    obtain rfl := Option.some.inj hv
    simp [no] at hp
  have no := (ap w).resolve_left (by simp [hx])
  refine ⟨⟨?_, ?_, Nat.le_max_left _ _, fun a ha => ?_, ?_⟩, trivial⟩
  · rintro c ⟨zs, hc⟩
    have e := other no.1 hc
    obtain ⟨v, hv, hp⟩ := hc
    exact ⟨zs, v, by simp [Store.update, e, hv], hp⟩
  · intro _ c rs hc
    have e := other no.2 hc
    obtain ⟨v, hv, hp⟩ := hc
    exact ⟨v, by simp [Store.update, e, hv], hp⟩
  · have e : a ≠ r.addr := fun e => by simp [← e, ha] at free
    simp [Store.update, e]
  · rintro _ c ⟨zs, v, hv, hp⟩
    by_cases e : c.addr = r.addr
    · exact ⟨ys, _, by simp [Store.update, e], Storable.project_inject _⟩
    · exact ⟨zs, v, by simp [Store.update, e, hv], hp⟩

theorem good_flagPush {r : Ref (List Bool)} (h : FlagsThere F false H r) (b : Bool) :
    Good F H (fun _ _ => True) (modifyRef r (· ++ [b]) : HeapM V _) := by
  obtain ⟨xs, hx⟩ := h.2.1
  simp only [modifyRef]
  exact (good_read hx).bind fun K ys g _ => good_flagWrite (h.grows g) _

theorem good_flagStore {r : Ref (List Bool)} (h : FlagsThere F false H r) (k : Int) (v : Bool) :
    Good F H (fun _ _ => True) (flagStore r k v : HeapM V _) := by
  obtain ⟨xs, hx⟩ := h.2.1
  refine (good_read hx).bind fun K ys g _ => ?_
  split
  · exact good_flagWrite (h.grows g) _
  · exact good_index _

theorem good_push {r : Ref (List Int)} (h : There F false H r) (n : Int) :
    Good F H (fun _ _ => True) (modifyRef r (· ++ [n]) : HeapM V _) := by
  obtain ⟨xs, hx⟩ := h.1
  simp only [modifyRef]
  exact (good_read hx).bind fun K ys g _ => good_write (h.grows g) _

theorem good_takeOut {r : Ref (List Int)} (h : There F false H r) (v : Int) :
    Good F H (fun _ _ => True) (takeOut r v : HeapM V _) := by
  obtain ⟨xs, hx⟩ := h.1
  refine (good_read hx).bind fun K ys g _ => ?_
  split
  · exact good_write (h.grows g) _
  · exact good_throw ⟨_, .inr (.inl rfl)⟩

theorem good_store {r : Ref (List Int)} (h : There F false H r) (k v : Int) :
    Good F H (fun _ _ => True) (store r k v : HeapM V _) := by
  obtain ⟨xs, hx⟩ := h.1
  refine (good_read hx).bind fun K ys g _ => ?_
  split
  · exact good_write (h.grows g) _
  · exact good_index _

theorem good_row {r : Ref (List (Ref (List Int)))} (h : RowsThere F q H r) (k : Int) :
    Good F H (There F q) (listRefAt r k : HeapM V _) := by
  obtain ⟨-, rs, c, all⟩ := h
  simp only [listRefAt]
  refine (good_read c).bind ?_
  rintro K a - ⟨rfl, rfl⟩
  generalize (if k < 0 then k + (a.length : Int) else k) = j
  by_cases hj : j < 0
  · simp only [hj, ↓reduceIte]
    exact good_index _
  · simp only [hj, ↓reduceIte]
    cases e : a[j.toNat]? with
    | none => exact good_index _
    | some c => exact good_pure (all c (List.mem_of_getElem? e))

/-- A loop over a list of values, when each turn is good from any heap that comes after. -/
theorem good_forIn {σ : Type} (xs : List α) (s : σ) (f : α → σ → HeapM V (ForInStep σ))
    (hf : ∀ K a s, Grows F H K → Good F K (fun _ _ => True) (f a s)) : Good F H (fun _ _ => True) (forIn xs s f) := by
  suffices ∀ K s, Grows F H K → Good F K (fun _ _ => True) (forIn xs s f) from this H s (.refl H)
  induction xs with
  | nil => intro K s _; exact good_pure trivial
  | cons x xs ih =>
    intro K s g
    rw [List.forIn_cons]
    refine (hf K x s g).bind fun L t g' _ => ?_
    cases t with
    | done s => exact good_pure trivial
    | yield s => exact ih L s (g.trans g')

/-- The same when what holds of the state holds after each turn, in the heap that it leaves. -/
theorem good_forIn_keep {σ : Type} {P : Heap V → σ → Prop} (xs : List α) (s : σ) (f : α → σ → HeapM V (ForInStep σ)) (hs : P H s)
    (hf : ∀ K a s, Grows F H K → Good F K (fun L t => P L t.value) (f a s)) : Good F H P (forIn xs s f) := by
  suffices ∀ K s, Grows F H K → P K s → Good F K P (forIn xs s f) from this H s (.refl H) hs
  clear hs
  induction xs with
  | nil => intro K s _ h; exact good_pure h
  | cons x xs ih =>
    intro K s g _
    rw [List.forIn_cons]
    refine (hf K x s g).bind fun L t g' h => ?_
    cases t with
    | done s => exact good_pure h
    | yield s => exact ih L s (g.trans g') h

/-- What a result is, by its kind. -/
def Meaning.Good (m : Meaning V) (fn : Fn) : Prop :=
  ∀ (F : Nat → Prop) (H : Heap V) (args : List Arg), List.Forall₂ (Fit F false H) args fn.params →
    match fn.res with
    | .int => Blocks.Good F H (fun _ _ => True) (m.int args)
    | .ref => Blocks.Good F H (There F false) (m.ref args)
    | .bool => Blocks.Good F H (fun _ _ => True) (m.bool args)
    | .none => Blocks.Good F H (fun _ _ => True) (m.unit args)

/-- What the check knows of the names is true on the heap. -/
structure Holds (F : Nat → Prop) (q : Bool) (H : Heap V) (k : Known) (r : REnv) (w : WEnv) : Prop where
  refs : ∀ x ∈ k.refs, There F q H (r x)
  rows : ∀ x ∈ k.rows, RowsThere F q H (w x)
  flags : ∀ x ∈ k.flagRefs, FlagsThere F q H (flagRef (r x))

theorem Holds.grows {k : Known} {r : REnv} {w : WEnv} (h : Holds F q H k r w) (g : Grows F H K) : Holds F q K k r w :=
  ⟨fun x hx => (h.refs x hx).grows g, fun x hx => (h.rows x hx).grows g, fun x hx => (h.flags x hx).grows g⟩

theorem ints_fit {as : List Arg} {ts : List Ty} (all : ts.all (fun t => t == .int || t == .bool) = true) (h : List.Forall₂ (Fit F q H) as ts) :
    List.Forall₂ (Fit F false H) as ts := by
  induction h with
  | nil => exact .nil
  | @cons a t _ _ ha _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at all
    obtain ⟨rfl | rfl, all⟩ := all
    all_goals
      refine .cons ?_ (ih all)
      cases a <;> simp_all [Fit]

variable {T : Table V} {k : Known}

/-- What a term does, by what it is asked for. -/
def Want.good (T : Table V) (F : Nat → Prop) (q : Bool) (H : Heap V) (e : Env) (r : REnv) (w : WEnv) (a : Term) : Want → Prop
  | .int => Good F H (fun _ _ => True) (a.runInt T e r w)
  | .ref => Good F H (There F q) (a.runRef T e r w)
  | .bool => Good F H (fun _ _ => True) (a.runBool T e r w)
  | .links => ∀ m, Good F H (fun _ _ => True) (a.runLinks T e r w m)
  | .args ts => Good F H (fun K as => List.Forall₂ (Fit F q K) as ts) (a.runArgs T e r w)
  | .ints => Good F H (fun _ _ => True) (a.runInts T e r w)

/-- A call that the check lets pass; in a `quiet` place, only of a function that is given integers. -/
theorem call_fit (hT : ∀ f g, k.fn? f = some g → (T f).Good g) {f : Nat} {res : Res} {fits : List Ty → Bool} {as : Term}
    {e : Env} {r : REnv} {w : WEnv}
    (hc : k.calls f res fits = true) (hq : q = true → k.apart f = true)
    (ih : ∀ ts, fits ts = true → Good F H (fun K vs => List.Forall₂ (Fit F q K) vs ts) (as.runArgs T e r w)) :
    ∃ g : Fn, g.res = res ∧ (T f).Good g ∧
      Good F H (fun K vs => List.Forall₂ (Fit F false K) vs g.params) (as.runArgs T e r w) := by
  unfold Known.calls at hc
  split at hc
  · next g hg =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    refine ⟨g, hc.1, hT f g hg, (ih _ hc.2).imp fun K vs hv => ?_⟩
    cases q with
    | false => exact hv
    | true => exact ints_fit (by simpa [Known.apart, hg] using hq rfl) hv
  · simp at hc

theorem term_good (hT : ∀ f g, k.fn? f = some g → (T f).Good g) (e : Env) (r : REnv) (w : WEnv) (a : Term) :
    ∀ (H : Heap V) (want : Want), Holds F q H k r w → a.is k want = true → (q = true → a.quiet k = true) →
      want.good T F q H e r w a := by
  induction a with
  | lit n => intro H want h ht _; cases want <;> simp [Term.is] at ht; exact good_unit n
  | var x =>
    intro H want h ht _
    cases want <;> simp [Term.is] at ht
    · exact good_unit (e x)
    · exact good_pure (h.refs x ht)
  | truth b => intro H want h ht _; cases want <;> simp [Term.is] at ht; exact good_unit b
  | neg a ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    exact (ih H .int h ht hq).bind fun _ _ _ _ => good_pure trivial
  | bin o a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    exact (iha H .int h ht.1 fun x => (hq x).1).bind fun K _ g _ =>
      (ihb K .int (h.grows g) ht.2 fun x => (hq x).2).bind fun _ _ _ _ => good_pure trivial
  | bits o a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    exact (iha H .int h ht.1 fun x => (hq x).1).bind fun K _ g _ =>
      (ihb K .int (h.grows g) ht.2 fun x => (hq x).2).bind fun _ _ _ _ => good_pure trivial
  | pow a n ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    exact (ih H .int h ht hq).bind fun _ _ _ _ => good_pure trivial
  | cmp o a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    exact (iha H .int h ht.1 fun x => (hq x).1).bind fun K _ g _ =>
      (ihb K .int (h.grows g) ht.2 fun x => (hq x).2).bind fun _ _ _ _ => good_pure trivial
  | flag x => intro H want h ht _; cases want <;> simp [Term.is] at ht; exact good_unit (toFlag (e x))
  | chain a rest iha ihr =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    exact (iha H .int h ht.1 fun x => (hq x).1).bind fun K m g _ => ihr K .links (h.grows g) ht.2 (fun x => (hq x).2) m
  | last o b ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    exact fun m => (ih H .int h ht hq).bind fun _ _ _ _ => good_pure trivial
  | link o b rest ihb ihr =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    refine fun m => (ihb H .int h ht.1 fun x => (hq x).1).bind fun K n g _ => ?_
    split
    · exact ihr K .links (h.grows g) ht.2 (fun x => (hq x).2) n
    · exact good_pure trivial
  | quo a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    refine (iha H .int h ht.1 fun x => (hq x).1).bind fun K _ g _ =>
      (ihb K .int (h.grows g) ht.2 fun x => (hq x).2).bind fun _ _ _ _ => ?_
    split
    · exact good_zero _
    · exact good_pure trivial
  | rem a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    refine (iha H .int h ht.1 fun x => (hq x).1).bind fun K _ g _ =>
      (ihb K .int (h.grows g) ht.2 fun x => (hq x).2).bind fun _ _ _ _ => ?_
    split
    · exact good_zero _
    · exact good_pure trivial
  | not a ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    exact (ih H .bool h ht hq).bind fun _ _ _ _ => good_pure trivial
  | both a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    refine (iha H .bool h ht.1 fun x => (hq x).1).bind fun K _ g _ => ?_
    split
    · exact ihb K .bool (h.grows g) ht.2 fun x => (hq x).2
    · exact good_pure trivial
  | either a b iha ihb =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    refine (iha H .bool h ht.1 fun x => (hq x).1).bind fun K _ g _ => ?_
    split
    · exact good_pure trivial
    · exact ihb K .bool (h.grows g) ht.2 fun x => (hq x).2
  | len a ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    refine (ih H .ref h ht hq).bind fun K c _ hc => ?_
    obtain ⟨xs, hx⟩ := hc.1
    exact (good_read hx).bind fun _ _ _ _ => good_pure trivial
  | rowCount x =>
    intro H want h ht _
    cases want <;> simp [Term.is] at ht
    obtain ⟨-, rs, hr, -⟩ := h.rows x ht
    exact (good_read hr).bind fun _ _ _ _ => good_pure trivial
  | item a i iha ihi =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hq
    refine (iha H .ref h ht.1 fun x => (hq x).1).bind fun K c g hc =>
      (ihi K .int (h.grows g) ht.2 fun x => (hq x).2).bind fun L n g' _ => ?_
    obtain ⟨xs, hx⟩ := (hc.grows g').1
    refine (good_read hx).bind fun M ys _ _ => ?_
    split
    · exact good_pure trivial
    · exact good_index _
  | pop a i iha ihi =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    obtain rfl : q = false := by simpa [Term.quiet] using hq
    refine (iha H .ref h ht.1 (by simp)).bind fun K c g hc =>
      (ihi K .int (h.grows g) ht.2 (by simp)).bind fun L n g' _ => ?_
    have hc := hc.grows g'
    obtain ⟨xs, hx⟩ := hc.1
    refine (good_read hx).bind fun M ys g'' _ => ?_
    split
    · exact (good_write (hc.grows g'') _).bind fun _ _ _ _ => good_pure trivial
    · unfold popError
      split
      · exact good_index _
      · exact good_throw ⟨_, .inr (.inr (.inr rfl))⟩
  | row x i ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    exact (ih H .int h ht.2 hq).bind fun K n g _ => good_row ((h.rows x ht.1).grows g) n
  | new as ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    exact (ih H .ints h ht hq).bind fun K xs _ _ => good_alloc xs
  | call f as ih =>
    intro H want h ht hq
    simp only [Term.quiet, Bool.and_eq_true] at hq
    have key {res : Res} (hc : k.calls f res (fun ts => as.is k (.args ts)) = true) :=
      call_fit (F := F) (H := H) (e := e) (r := r) (w := w) hT hc (fun x => (hq x).1) fun ts hts => ih H (.args ts) h hts fun x => (hq x).2
    cases want <;> simp only [Term.is, Bool.false_eq_true] at ht
    all_goals
      obtain ⟨g, hr, hg, ha⟩ := key ht
      refine ha.bind fun K vs _ hv => ?_
      have := hg F K vs hv
      rw [hr] at this
    · exact this
    · exact this.imp fun _ _ h => h.weaken
    · exact this
  | nil =>
    intro H want h ht _
    cases want with
    | args ts => cases ts <;> simp [Term.is] at ht; exact good_pure (P := fun K vs => List.Forall₂ (Fit F q K) vs []) .nil
    | ints => exact good_unit ([] : List Int)
    | _ => simp [Term.is] at ht
  | int a rest iha ihr =>
    intro H want h ht hq
    simp only [Term.quiet, Bool.and_eq_true] at hq
    match want, ht with
    | .args (.int :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (iha H .int h ht.1 fun x => (hq x).1).bind fun K v g _ =>
        (ihr K (.args ts) (h.grows g) ht.2 fun x => (hq x).2).bind fun L vs _ hv => good_pure (.cons trivial hv)
    | .ints, ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (iha H .int h ht.1 fun x => (hq x).1).bind fun K v g _ =>
        (ihr K .ints (h.grows g) ht.2 fun x => (hq x).2).bind fun _ _ _ _ => good_pure trivial
    | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.ints :: _), ht | .args (.rows :: _), ht
    | .args (.bool :: _), ht | .args (.flags :: _), ht => simp [Term.is] at ht
  | ref a rest iha ihr =>
    intro H want h ht hq
    simp only [Term.quiet, Bool.and_eq_true] at hq
    match want, ht with
    | .args (.ints :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (iha H .ref h ht.1 fun x => (hq x).1).bind fun K v g hc =>
        (ihr K (.args ts) (h.grows g) ht.2 fun x => (hq x).2).bind fun L vs g' hv => good_pure (.cons (hc.grows g') hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.rows :: _), ht
    | .args (.bool :: _), ht | .args (.flags :: _), ht => simp [Term.is] at ht
  | rows x rest ihr =>
    intro H want h ht hq
    match want, ht with
    | .args (.rows :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (ihr H (.args ts) h ht.2 hq).bind fun L vs g hv => good_pure (.cons ((h.rows x (by simpa using ht.1)).grows g) hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.ints :: _), ht
    | .args (.bool :: _), ht | .args (.flags :: _), ht => simp [Term.is] at ht
  | holds a rest iha ihr =>
    intro H want h ht hq
    simp only [Term.quiet, Bool.and_eq_true] at hq
    match want, ht with
    | .args (.bool :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (iha H .bool h ht.1 fun x => (hq x).1).bind fun K v g _ =>
        (ihr K (.args ts) (h.grows g) ht.2 fun x => (hq x).2).bind fun L vs _ hv => good_pure (.cons trivial hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.ints :: _), ht
    | .args (.rows :: _), ht | .args (.flags :: _), ht => simp [Term.is] at ht

  | flagItem x a ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    refine (ih H .int h ht.2 hq).bind fun K n g _ => ?_
    obtain ⟨ys, hy⟩ := ((h.grows g).flags x ht.1).2.1
    refine (good_read hy).bind fun _ _ _ _ => ?_
    split
    · exact good_pure trivial
    · exact good_index _
  | flagPop x a ih =>
    intro H want h ht hq
    cases want <;> simp [Term.is] at ht
    obtain rfl : q = false := by simpa [Term.quiet] using hq
    refine (ih H .int h ht.2 (by simp)).bind fun K n g _ => ?_
    have there := (h.grows g).flags x ht.1
    obtain ⟨ys, hy⟩ := there.2.1
    refine (good_read hy).bind fun L _ g' _ => ?_
    split
    · exact (good_flagWrite (there.grows g') _).bind fun _ _ _ _ => good_pure trivial
    · unfold flagPopError
      split
      · exact good_index _
      · exact good_throw ⟨_, .inr (.inr (.inr rfl))⟩
  | flagSize x =>
    intro H want h ht _
    cases want <;> simp [Term.is] at ht
    obtain ⟨ys, hy⟩ := (h.flags x ht).2.1
    exact (good_read hy).bind fun _ _ _ _ => good_pure trivial
  | flags x rest ihr =>
    intro H want h ht hq
    match want, ht with
    | .args (.flags :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (ihr H (.args ts) h ht.2 hq).bind fun L vs g hv => good_pure (.cons ((h.flags x (by simpa using ht.1)).grows g) hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.ints :: _), ht
    | .args (.bool :: _), ht | .args (.rows :: _), ht => simp [Term.is] at ht

/-- What a result is, by its kind. -/
def Gives (F : Nat → Prop) (q : Bool) (H : Heap V) : (res : Res) → res.type → Prop
  | .ref, c => There F q H c | .int, _ | .bool, _ | .none, _ => True

/-- What is done where a path ends is good: in a function that gives `res`, or in a turn. -/
structure Ends.Good {γ : Type} (F : Nat → Prop) (q : Bool) (P : Heap V → γ → Prop) (res : Res) (t : Place) (E : Ends V γ) : Prop where
  int : t = .top → res = .int → ∀ H n, Blocks.Good F H P (E.int n)
  ref : t = .top → res = .ref → ∀ H c, There F q H c → Blocks.Good F H P (E.ref c)
  bool : t = .top → res = .bool → ∀ H b, Blocks.Good F H P (E.bool b)
  unit : t = .top → res = .none → ∀ H, Blocks.Good F H P E.unit
  next : t ≠ .top → ∀ H e, Blocks.Good F H P (E.next e)
  stop : t ≠ .top → ∀ H e, Blocks.Good F H P (E.stop e)
  out : t ≠ .turn → ∀ H v e, Gives F q H res v → Blocks.Good F H P (E.out res v e)

/-- The ends of a turn give a value, whatever it is. -/
theorem turn_ends {σ : Type} (res : Res) (a b : Env → σ) :
    Ends.Good (V := V) F q (fun _ _ => True) res .turn { next := fun e => pure (a e), stop := fun e => pure (b e) } :=
  ⟨by simp, by simp, by simp, by simp, fun _ _ _ => good_pure trivial, fun _ _ _ => good_pure trivial, by simp⟩

/-- In a turn that may end the function, the result that the state then has is one. -/
theorem out_ends {σ : Type} (res : Res) (a b c : Env → σ) :
    Ends.Good (V := V) F q (fun K (s : ForInStep (Option res.type × σ)) => (∀ v, s.value.1 = some v → Gives F q K res v) ∧ ∀ u, s = .yield u → u.1 = none) res .out
      { next := fun e => pure (.yield (none, a e)), stop := fun e => pure (.done (none, b e)), out := leave res c } :=
  ⟨by simp, by simp, by simp, by simp, fun _ _ _ => good_pure (by simp +contextual [ForInStep.value, eq_comm]), fun _ _ _ => good_pure (by simp [ForInStep.value]),
    fun _ H v e h => by
      have : leave (V := V) res c res v e = pure (.done (some v, c e)) := by cases res <;> rfl
      simp only [this]
      exact good_pure ⟨fun u hu => (by cases hu; exact h), by simp⟩⟩

/-- Which names are integers says nothing of what is written. -/
theorem Block.quiet_ints (b : Block) (k : Known) (is : List Nat) : b.quiet { k with ints := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with ints := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  have u (s : Source) : s.quiet { k with ints := is } = s.quiet k := by cases s <;> simp only [Source.quiet, t]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem Block.quiet_flags (b : Block) (k : Known) (is : List Nat) : b.quiet { k with flags := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with flags := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  have u (s : Source) : s.quiet { k with flags := is } = s.quiet k := by cases s <;> simp only [Source.quiet, t]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem Block.quiet_refs (b : Block) (k : Known) (is : List Nat) : b.quiet { k with refs := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with refs := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  have u (s : Source) : s.quiet { k with refs := is } = s.quiet k := by cases s <;> simp only [Source.quiet, t]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem Block.quiet_flagRefs (b : Block) (k : Known) (is : List Nat) : b.quiet { k with flagRefs := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with flagRefs := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  have u (s : Source) : s.quiet { k with flagRefs := is } = s.quiet k := by cases s <;> simp only [Source.quiet, t]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem Source.enter_fns {k : Known} {i : Nat} {s : Source} : (s.enter i k).fns = k.fns := by cases s <;> rfl
theorem Block.quiet_enter (b : Block) (k : Known) (i : Nat) (s : Source) : b.quiet (s.enter i k) = b.quiet k := by
  cases s <;> first | exact b.quiet_ints k _ | exact b.quiet_flags k _
/-- The names of a turn hold no list. -/
theorem Holds.enter {k : Known} {r : REnv} {w : WEnv} {i : Nat} {s : Source} (h : Holds F q H k r w) : Holds F q H (s.enter i k) r w := by
  cases s <;> exact ⟨h.refs, h.rows, h.flags⟩

/-! ## The end of a `while` -/

attribute [local instance] Calls.instMonadTailHeapM

/-- The value of a term that is `flat`, where `sz` has the lengths. -/
def Term.at (sz : Nat → Int) (e : Env) : Term → Int
  | .lit n => n | .var x => e x | .neg a => -a.at sz e | .bin o a b => o.eval (a.at sz e) (b.at sz e) | .len (.var y) => sz y | _ => 0

/-- The lists `S` have the lengths `sz`. -/
def Long (S : List Nat) (r : REnv) (sz : Nat → Int) (H : Heap V) : Prop :=
  ∀ y ∈ S, ∃ ys : List Int, Cell H (r y) ys ∧ (ys.length : Int) = sz y

theorem Holds.frozen {k : Known} {r : REnv} {w : WEnv} {F' : Nat → Prop} (h : Holds F q H k r w) : Holds F' true H k r w :=
  ⟨fun x hx => ⟨(h.refs x hx).1, .inl rfl⟩, fun x hx => (h.rows x hx).imp id fun ⟨rs, hr, all⟩ =>
    ⟨rs, hr, fun c hc => ⟨(all c hc).1, .inl rfl⟩⟩, fun x hx => (h.flags x hx).imp id fun a => ⟨a.1, .inl rfl⟩⟩

theorem Holds.free {k : Known} {r : REnv} {w : WEnv} (h : Holds F q H k r w) : Holds (fun _ => False) false H k r w :=
  ⟨fun x hx => ⟨(h.refs x hx).1, .inr id⟩, fun x hx => (h.rows x hx).imp id fun ⟨rs, hr, all⟩ =>
    ⟨rs, hr, fun c hc => ⟨(all c hc).1, .inr id⟩⟩, fun x hx => (h.flags x hx).imp id fun a => ⟨a.1, .inr id⟩⟩

theorem Long.of_good {S : List Nat} {r : REnv} {sz : Nat → Int} {P : Heap V → α → Prop} {m : HeapM V α} {a : α} (h : Long S r sz H)
    (g : S ≠ [] → Good (fun a => ∃ y ∈ S, a = (r y).addr) H P m) (run : runFrom m H = (.ok a, K)) : Long S r sz K := by
  intro y hy
  have := g (by rintro rfl; simp at hy) fun a ⟨z, hz, e⟩ => by
    obtain ⟨ys, ⟨v, hv, _⟩, _⟩ := h z hz
    rcases Nat.lt_or_ge a H.next with lt | ge
    · exact lt
    · rw [← e, H.wf a ge] at hv; simp at hv
  rw [run] at this
  obtain ⟨ys, ⟨v, hv, hp⟩, l⟩ := h y hy
  exact ⟨ys, ⟨v, (this.1.same _ ⟨y, hy, rfl⟩).trans hv, hp⟩, l⟩

theorem flat_run {r : REnv} {w : WEnv} {sz : Nat → Int} {e : Env} : ∀ (a : Term), a.flat = true → Long a.sizes r sz H →
    runFrom (a.runInt T e r w) H = (.ok (a.at sz e), H)
  | .lit n, _, _ | .var x, _, _ => rfl
  | .neg a, f, l => by
    simp only [Term.runInt]; rw [runFrom_bind (flat_run a f l)]; rfl
  | .bin o a b, f, l => by
    simp only [Term.flat, Bool.and_eq_true] at f
    simp only [Term.runInt]
    rw [runFrom_bind (flat_run a f.1 fun y hy => l y (List.mem_append_left _ hy)),
      runFrom_bind (flat_run b f.2 fun y hy => l y (List.mem_append_right _ hy))]; rfl
  | .len (.var y), _, l => by
    obtain ⟨ys, hc, e⟩ := l y (by simp [Term.sizes])
    simp only [Term.runInt, Term.runRef, pure_bind]
    rw [runFrom_bind (read_cell hc)]
    simp only [Term.at, ← e]; rfl

theorem at_congr {sz : Nat → Int} {e e' : Env} : ∀ (a : Term), (∀ y ∈ a.vars, e y = e' y) → a.at sz e = a.at sz e'
  | .var x, h => h x (by simp [Term.vars])
  | .neg a, h => by simp only [Term.at, at_congr a h]
  | .bin o a b, h => by
    simp only [Term.at, at_congr a fun y hy => h y (List.mem_append_left _ hy), at_congr b fun y hy => h y (List.mem_append_right _ hy)]
  | .lit _, _ => rfl
  | .len a, _ => by cases a <;> rfl
  | .bits .., _ | .pow .., _ | .quo .., _ | .rem .., _ | .rowCount _, _ | .item .., _ | .pop .., _ | .row .., _ | .new _, _ | .call .., _
  | .nil, _ | .int .., _ | .ref .., _ | .rows .., _ | .holds .., _ | .truth _, _ | .cmp .., _ | .flag _, _ | .chain .., _ | .link .., _
  | .last .., _ | .not _, _ | .both .., _ | .either .., _ | .flagItem .., _ | .flagPop .., _ | .flagSize _, _ | .flags .., _ => rfl

/-- A test that is true says of each of its pairs that the first is not above the second. -/
theorem pairs_hold {k : Known} (hT : ∀ f g, k.fn? f = some g → (T f).Good g) {e : Env} {r : REnv} {w : WEnv} {sz : Nat → Int} {lo hi : Term}
    {pos : Bool} (fl : lo.flat = true) (fh : hi.flat = true) : ∀ (c : Term) (H K : Heap V), Holds (fun _ => False) false H k r w →
      c.is k .bool = true → (lo.sizes ++ hi.sizes ≠ [] → c.quiet k = true) → (lo, hi, pos) ∈ c.pairs → Long (lo.sizes ++ hi.sizes) r sz H →
      runFrom (c.runBool T e r w) H = (.ok true, K) → lo.at sz e ≤ hi.at sz e ∧ (pos = true → 1 ≤ hi.at sz e) := by
  intro c
  induction c with
  | cmp o a b =>
    intro H K _ _ _ m l run
    have two {a b : Term} (fa : a.flat = true) (fb : b.flat = true) (la : Long a.sizes r sz H) (lb : Long b.sizes r sz H) (o : Rel)
        (run : runFrom ((Term.cmp o a b).runBool T e r w) H = (.ok true, K)) : o.test (a.at sz e) (b.at sz e) = true := by
      simp only [Term.runBool] at run
      rw [runFrom_bind (flat_run a fa la), runFrom_bind (flat_run b fb lb)] at run
      injection run with h _; injection h
    have ll : Long lo.sizes r sz H := fun y hy => l y (List.mem_append_left _ hy)
    have lh : Long hi.sizes r sz H := fun y hy => l y (List.mem_append_right _ hy)
    cases o <;> simp only [Term.pairs, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at m
    all_goals
      obtain ⟨rfl, rfl, hp⟩ := m
      have t := two ‹_› ‹_› ‹_› ‹_› _ run
      simp only [Rel.test, decide_eq_true_eq] at t
      refine ⟨by omega, fun p => ?_⟩
      rw [hp] at p
      split at p <;> first | (simp only [decide_eq_true_eq] at p; simp only [Term.at] at t; omega) | simp at p
  | both a b iha ihb =>
    intro H K h ht hs m l run
    simp only [Term.is, Bool.and_eq_true] at ht
    simp only [Term.quiet, Bool.and_eq_true] at hs
    simp only [Term.runBool] at run
    have good := term_good hT e r w a H .bool h ht.1 (by simp)
    rcases ra : runFrom (a.runBool T e r w) H with ⟨x | v, L⟩
    · rw [runFrom_error ra] at run; simp at run
    · rw [runFrom_bind ra] at run
      cases v with
      | false => exact absurd (congrArg Prod.fst run) (by rintro ⟨⟩)
      | true =>
        simp only [↓reduceIte] at run
        rcases List.mem_append.mp m with m | m
        · exact iha H L h ht.1 (fun x => (hs x).1) m l ra
        · have good := good (by simp)
          rw [ra] at good
          refine ihb L K (h.grows good.1) ht.2 (fun x => (hs x).2) m ?_ run
          exact l.of_good (fun ne => term_good (q := true) hT e r w a H .bool h.frozen ht.1 fun _ => (hs ne).1) ra
  | _ => intro H K _ _ _ m; simp [Term.pairs] at m

/-- What a turn that comes back has done: `hi - lo` is less by `d` than the difference `D`, and the names out of the state are as they were. -/
structure Near (lo hi : Term) (sz : Nat → Int) (state : List Slot) (e₀ : Env) (d : Int) (e : Env) : Prop where
  less : hi.at sz e - lo.at sz e ≤ hi.at sz e₀ - lo.at sz e₀ - d
  kept : ∀ y ∈ lo.vars ++ hi.vars, (y, false) ∉ state → e y = e₀ y

open Classical in
/-- `z` is what the turn does where `p` is not so. -/
noncomputable def Ends.guard {γ : Type} (E : Ends V γ) (p : Env → Prop) (z : Env → HeapM V γ) : Ends V γ :=
  { E with next := fun e => if p e then E.next e else z e }

theorem moved_run {e : Env} {r : REnv} {w : WEnv} {y : Nat} : ∀ (a : Term) (c : Int), a.moved y = some c →
    (a.runInt T e r w : HeapM V Int) = pure (e y + c)
  | .var z, c, h => by
    simp only [Term.moved] at h
    split at h <;> simp at h
    subst h; simp [Term.runInt, *]
  | .bin .add a (.lit n), c, h => by
    simp only [Term.moved, Option.map_eq_some_iff] at h
    obtain ⟨d, h, rfl⟩ := h
    simp only [Term.runInt, moved_run a d h, pure_bind, Op.eval, Int.add_assoc]
  | .bin .add (.lit n) a, c, h => by
    by_cases l : ∃ m, a = .lit m
    · obtain ⟨m, rfl⟩ := l; simp [Term.moved] at h
    · have h' : (a.moved y).map (n + ·) = some c := by
        cases a <;> exact h
      simp only [Option.map_eq_some_iff] at h'
      obtain ⟨d, h', rfl⟩ := h'
      simp only [Term.runInt, moved_run a d h', pure_bind, Op.eval]
      exact congrArg pure (by omega)
  | .bin .sub a (.lit n), c, h => by
    simp only [Term.moved, Option.map_eq_some_iff] at h
    obtain ⟨d, h, rfl⟩ := h
    simp only [Term.runInt, moved_run a d h, pure_bind, Op.eval]
    exact congrArg pure (by omega)

theorem load_out {y : Nat} : ∀ (xs : List Slot) (s : Slots xs) (e : Env), y ∉ xs.map (·.1) → load xs s e y = e y
  | [], _, _, _ => rfl
  | [(x, false)], _, e, h | [(x, true)], _, e, h => by simp at h; simp [load, Env.set, h]
  | (x, false) :: z :: xs, s, e, h | (x, true) :: z :: xs, s, e, h => by
    rw [load, load_out (z :: xs) s.2 _ fun m => h (List.mem_cons_of_mem _ m)]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Env.set, h.1]
theorem loadT_out {B : Type} {y : Nat} : ∀ (xs : List Slot) (s : Tup B xs) (e : Env), y ∉ xs.map (·.1) → loadT xs s e y = e y
  | [], _, _, _ => rfl
  | (x, false) :: xs, s, e, h | (x, true) :: xs, s, e, h => by
    rw [loadT, loadT_out xs s.2 _ fun m => h (List.mem_cons_of_mem _ m)]
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [Env.set, h.1]

theorem nears_run {lo hi : Term} {pos : Bool} {state : List Slot} {w : WEnv} {sz : Nat → Int} {e₀ : Env} (hpos : pos = true → 1 ≤ hi.at sz e₀)
    {γ : Type} (E : Ends V γ) (z : Env → HeapM V γ) (b : Block) : ∀ (first : Bool) (d : Int) (e : Env) (r : REnv),
      b.nears lo hi pos state first d = true → Near lo hi sz state e₀ d e → (first = true → hi.at sz e = hi.at sz e₀ ∧ lo.at sz e = lo.at sz e₀) →
      b.run T w γ E e r = b.run T w γ (E.guard (Near lo hi sz state e₀ 1) z) e r := by
  have loop {state' : List Slot} (h : (lo.vars ++ hi.vars).all (fun y => !(state'.map (·.1)).contains y) = true) :
      ∀ y ∈ lo.vars ++ hi.vars, y ∉ state'.map (·.1) := by
    intro y hy; simpa using List.all_eq_true.mp h y hy
  have same {e e' : Env} (h : ∀ y ∈ lo.vars ++ hi.vars, e' y = e y) : hi.at sz e' = hi.at sz e ∧ lo.at sz e' = lo.at sz e :=
    ⟨at_congr hi fun y hy => h y (List.mem_append_right _ hy), at_congr lo fun y hy => h y (List.mem_append_left _ hy)⟩
  have go {e e' : Env} {d : Int} (h : ∀ y ∈ lo.vars ++ hi.vars, e' y = e y) (n : Near lo hi sz state e₀ d e) : Near lo hi sz state e₀ d e' :=
    ⟨by rw [(same h).1, (same h).2]; exact n.less, fun y hy hs => (h y hy).trans (n.kept y hy hs)⟩
  induction b with
  | next =>
    intro first d e r h n _
    simp only [Block.nears, decide_eq_true_eq] at h
    have : Near lo hi sz state e₀ 1 e := ⟨by have := n.less; omega, n.kept⟩
    simp only [Block.run, Ends.guard, this, ↓reduceIte]
  | set y a k ih =>
    intro first d e r h n hf
    simp only [Block.nears] at h
    simp only [Block.run]
    split at h
    · next inn =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨st, h⟩ := h
      have st : (y, false) ∈ state := by simpa using st
      -- `y` is one of the two ends, and the other does not read it.
      have step (d' : Int) (v : Int) (hk : k.nears lo hi pos state false d' = true)
          (l : hi.at sz (e.set y v) - lo.at sz (e.set y v) ≤ hi.at sz e₀ - lo.at sz e₀ - d') :
          k.run T w γ E (e.set y v) r = k.run T w γ (E.guard (Near lo hi sz state e₀ 1) z) (e.set y v) r :=
        ih false d' _ r hk ⟨l, fun x hx hs => by
          have : x ≠ y := fun e => hs (e ▸ st)
          simpa [Env.set, this] using n.kept x hx hs⟩ (by simp)
      have other (a : Term) (v : Int) (ha : a.vars.contains y = false) : a.at sz (e.set y v) = a.at sz e :=
        at_congr a fun x hx => by
          have : x ≠ y := fun e => by simp [← e, hx] at ha
          simp [Env.set, this]
      have less := n.less
      split at h
      · next is =>
        simp only [beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at is
        obtain ⟨rfl, nh⟩ := is
        split at h
        · next c hc =>
          rw [moved_run a c hc, pure_bind, pure_bind]
          refine step (d + c) _ h ?_
          rw [other hi _ nh]
          simp only [Term.at, Env.set, ↓reduceIte] at less ⊢
          omega
        · simp at h
      · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        obtain ⟨⟨rfl, nl⟩, h⟩ := h
        split at h
        · next c hc =>
          rw [moved_run a c hc, pure_bind, pure_bind]
          refine step (d - c) _ h ?_
          rw [other lo _ nl]
          simp only [Term.at, Env.set, ↓reduceIte] at less ⊢
          omega
        · simp only [Bool.and_eq_true] at h
          obtain ⟨⟨⟨ff, hp⟩, ha⟩, h⟩ := h
          unfold Term.halves at ha
          split at ha
          · next x c _ =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
            obtain ⟨rfl, hc⟩ := ha
            have c0 : c ≠ 0 := by omega
            simp only [Term.runInt, pure_bind, c0, ↓reduceIte]
            refine step 1 _ h ?_
            rw [other lo _ nl, (hf ff).2]
            have h1 := hpos hp
            have h2 := (hf ff).1
            simp only [Term.at, Env.set, ↓reduceIte] at h1 h2 ⊢
            have : (e x).fdiv c ≤ e x - 1 := by
              rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
              have : (e x) / c < e x := Int.ediv_lt_of_lt_mul (by omega) (by nlinarith)
              omega
            omega
          · simp at ha
    · next out =>
      refine bind_congr fun v => ?_
      have eq : ∀ x ∈ lo.vars ++ hi.vars, (e.set y v) x = e x := fun x hx => by
        have : x ≠ y := fun e => out (by simpa [← e] using hx)
        simp [Env.set, this]
      exact ih first d _ r h (go eq n) fun f => by rw [(same eq).1, (same eq).2]; exact hf f
  | mark y a k ih =>
    intro first d e r h n hf
    simp only [Block.nears, Bool.and_eq_true] at h
    simp only [Block.run]
    refine bind_congr fun v => ?_
    have eq : ∀ x ∈ lo.vars ++ hi.vars, (e.set y (ofFlag v)) x = e x := fun x hx => by
      have : x ≠ y := fun e => by simp [← e, List.mem_append.mp hx] at h
      simp [Env.set, this]
    exact ih first d _ r h.2 (go eq n) fun f => by rw [(same eq).1, (same eq).2]; exact hf f
  | bind y a k ih => intro first d e r h n hf; simp only [Block.run]; exact bind_congr fun v => ih first d e _ h n hf
  | ite c a b iha ihb =>
    intro first d e r h n hf
    simp only [Block.nears, Bool.and_eq_true] at h
    simp only [Block.run, iha first d e r h.1 n hf, ihb first d e r h.2 n hf]
  | push _ _ k ih | flagPush _ _ k ih | flagPut _ _ _ k ih | remove _ _ k ih | put _ _ _ k ih | drop _ k ih | change _ _ _ _ k ih =>
    intro first d e r h n hf; simp only [Block.run, ih first d e r h n hf]
  | call res _ _ k ih => intro first d e r h n hf; cases res <;> simp only [Block.run, ih first d e r h n hf]
  | loop i src xs body k _ ih =>
    intro first d e r h n hf
    simp only [Block.nears, Bool.and_eq_true] at h
    have one s := ih first d (load xs s e) r h.2 (go (fun y hy => load_out xs s e (loop h.1 y hy)) n) fun f => by
      rw [(same fun y hy => load_out xs s e (loop h.1 y hy)).1, (same fun y hy => load_out xs s e (loop h.1 y hy)).2]; exact hf f
    have two s := ih first d (loadT (B := Nat) xs s e) r h.2 (go (fun y hy => loadT_out xs s e (loop h.1 y hy)) n) fun f => by
      rw [(same fun y hy => loadT_out xs s e (loop h.1 y hy)).1, (same fun y hy => loadT_out xs s e (loop h.1 y hy)).2]; exact hf f
    cases src <;> simp only [Block.run, looped, one, two]
  | loopOut res i src xs body k _ ih =>
    intro first d e r h n hf
    simp only [Block.nears, Bool.and_eq_true] at h
    have one s := ih first d (load xs s e) r h.2 (go (fun y hy => load_out xs s e (loop h.1 y hy)) n) fun f => by
      rw [(same fun y hy => load_out xs s e (loop h.1 y hy)).1, (same fun y hy => load_out xs s e (loop h.1 y hy)).2]; exact hf f
    have two s := ih first d (loadT (B := Nat) xs s e) r h.2 (go (fun y hy => loadT_out xs s e (loop h.1 y hy)) n) fun f => by
      rw [(same fun y hy => loadT_out xs s e (loop h.1 y hy)).1, (same fun y hy => loadT_out xs s e (loop h.1 y hy)).2]; exact hf f
    cases src <;> simp only [Block.run, loopedOut, one, two] <;> rfl
  | loopElse i src xs body k b _ ih ihb =>
    intro first d e r h n hf
    simp only [Block.nears, Bool.and_eq_true] at h
    have near {B : Type} (s : Tup B xs) := go (fun y hy => loadT_out xs s e (loop h.1.1 y hy)) n
    have firsts {B : Type} (s : Tup B xs) (f : first = true) : hi.at sz (loadT xs s e) = hi.at sz e₀ ∧ lo.at sz (loadT xs s e) = lo.at sz e₀ := by
      rw [(same fun y hy => loadT_out xs s e (loop h.1.1 y hy)).1, (same fun y hy => loadT_out xs s e (loop h.1.1 y hy)).2]; exact hf f
    have one s := ih first d (loadT (B := Bool) xs s e) r h.1.2 (near s) (firsts s)
    have two s := ih first d (loadT (B := Bool × Nat) xs s e) r h.1.2 (near s) (firsts s)
    have one' s := ihb first d (loadT (B := Bool) xs s e) r h.2 (near s) (firsts s)
    have two' s := ihb first d (loadT (B := Bool × Nat) xs s e) r h.2 (near s) (firsts s)
    cases src <;> simp only [Block.run, loopedElse, one, two, one', two']
  | loopElseOut res i src xs body k b _ ih ihb =>
    intro first d e r h n hf
    simp only [Block.nears, Bool.and_eq_true] at h
    have near {B : Type} (s : Tup B xs) := go (fun y hy => loadT_out xs s e (loop h.1.1 y hy)) n
    have firsts {B : Type} (s : Tup B xs) (f : first = true) : hi.at sz (loadT xs s e) = hi.at sz e₀ ∧ lo.at sz (loadT xs s e) = lo.at sz e₀ := by
      rw [(same fun y hy => loadT_out xs s e (loop h.1.1 y hy)).1, (same fun y hy => loadT_out xs s e (loop h.1.1 y hy)).2]; exact hf f
    have one s := ih first d (loadT (B := Bool) xs s e) r h.1.2 (near s) (firsts s)
    have two s := ih first d (loadT (B := Bool × Nat) xs s e) r h.1.2 (near s) (firsts s)
    have one' s := ihb first d (loadT (B := Bool) xs s e) r h.2 (near s) (firsts s)
    have two' s := ihb first d (loadT (B := Bool × Nat) xs s e) r h.2 (near s) (firsts s)
    cases src <;> simp only [Block.run, loopedElseOut, one, two, one', two'] <;> rfl
  | retInt | retRef | retBool | ret | raise | stop | out => intros; rfl

theorem load_save {e' e : Env} {y : Nat} : ∀ (xs : List Slot), (y, true) ∉ xs → (xs.map (·.1)).Nodup →
    load xs (save e' xs) e y = if (y, false) ∈ xs then e' y else e y
  | [], _, _ => by simp [load]
  | [(x, false)], _, _ => by
    by_cases h : y = x <;> simp [load, save, Env.set, h]
  | [(x, true)], n, _ => by
    have h : y ≠ x := fun h => n (by simp [h])
    simp [load, save, Env.set, h]
  | (x, false) :: z :: xs, n, d => by
    rw [List.map_cons, List.nodup_cons] at d
    rw [load, save, load_save (z :: xs) (fun m => n (List.mem_cons_of_mem _ m)) d.2]
    by_cases h : y = x
    · subst h
      have : (y, false) ∉ z :: xs := fun m => d.1 (List.mem_map_of_mem (f := (·.1)) m)
      simp [this, Env.set]
    · simp [Env.set, h]
  | (x, true) :: z :: xs, n, d => by
    rw [List.map_cons, List.nodup_cons] at d
    rw [load, save, load_save (z :: xs) (fun m => n (List.mem_cons_of_mem _ m)) d.2]
    have h : y ≠ x := fun h => n (by simp [h])
    simp [Env.set, h]
theorem loadT_save {B : Type} {b : B} {e' e : Env} {y : Nat} : ∀ (xs : List Slot), (y, true) ∉ xs → (xs.map (·.1)).Nodup →
    loadT xs (saveT e' b xs) e y = if (y, false) ∈ xs then e' y else e y
  | [], _, _ => by simp [loadT]
  | (x, false) :: xs, n, d => by
    rw [List.map_cons, List.nodup_cons] at d
    rw [loadT, saveT, loadT_save xs (fun m => n (List.mem_cons_of_mem _ m)) d.2]
    by_cases h : y = x
    · subst h
      have : (y, false) ∉ xs := fun m => d.1 (List.mem_map_of_mem (f := (·.1)) m)
      simp [this, Env.set]
    · simp [Env.set, h]
  | (x, true) :: xs, n, d => by
    rw [List.map_cons, List.nodup_cons] at d
    rw [loadT, saveT, loadT_save xs (fun m => n (List.mem_cons_of_mem _ m)) d.2]
    have h : y ≠ x := fun h => n (by simp [h])
    simp [Env.set, h]

theorem Good.also {P Q : Heap V → α → Prop} {m : HeapM V α} (g : Good F H P m) (h : ∀ K a, runFrom m H = (.ok a, K) → Q K a) :
    Good F H (fun K a => P K a ∧ Q K a) m := by
  intro fr
  have := g fr
  rcases e : runFrom m H with ⟨x | a, K⟩ <;> rw [e] at this
  · exact this
  · exact ⟨this.1, this.2, h K a e⟩

/-- A `while` that `finishes` ends as `R` says, or with an exception of the fragment. `env` reads the names in the state `σ`; `mk` and `mk'`
are the state after a turn and after a `break`, `o` a `return`, `dn` the state when the test is false. -/
theorem during_good {k : Known} (hT : ∀ f g, k.fn? f = some g → (T f).Good g) {w : WEnv} {res : Res} {t : Place} {body : Block}
    (ih : ∀ {F : Nat → Prop} {q : Bool} {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (H : Heap V) (e : Env) (r : REnv),
      Holds F q H k r w → E.Good F q P res t → (q = true → body.quiet k = true) → Good F H P (body.run T w γ E e r))
    {c : Term} {xs : List Slot} (hc : c.is k .bool = true) (fin : c.finishes k xs body = true) (nd : (xs.map (·.1)).Nodup)
    (hqc : q = true → c.quiet k = true) (hqb : q = true → body.quiet k = true) {r : REnv} (h : Holds F q H k r w) (ht : t ≠ .top)
    {σ : Type} (env : σ → Env) (mk mk' : σ → Env → σ) (o : σ → (r : Res) → r.type → Env → HeapM V (ForInStep σ)) (dn : σ → σ)
    (R : Heap V → σ → Prop)
    (henv : ∀ s e' y, (y, true) ∉ xs → env (mk s e') y = if (y, false) ∈ xs then e' y else env s y)
    (hR' : ∀ K s e', R K (mk' s e')) (hRd : ∀ K s, R K (dn s))
    (hoR : t ≠ .turn → ∀ s K v e', Gives F q K res v → Good F K (fun L u => R L u.value ∧ ∀ s', u ≠ .yield s') (o s res v e'))
    (hoT : t ≠ .turn → ∀ (F' : Nat → Prop) s K v e', Good F' K (fun _ _ => True) (o s res v e')) (s : σ) :
    Good F H R (forIn Lean.Loop.mk s fun _ s => do
      if ← c.runBool T (env s) r w then
        body.run T w (ForInStep σ) { next := fun e => pure (.yield (mk s e)), stop := fun e => pure (.done (mk' s e)), out := o s } (env s) r
      else return .done (dn s)) := by
  obtain ⟨⟨lo, hi, pos⟩, mem, ok⟩ := List.any_eq_true.mp fin
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨fl, fh⟩, flags⟩, still⟩, near⟩ := ok
  have flags : ∀ y ∈ lo.vars ++ hi.vars, (y, true) ∉ xs := by
    intro y hy; simpa using List.all_eq_true.mp flags y hy
  have quiet (ne : lo.sizes ++ hi.sizes ≠ []) := still.resolve_left ne
  obtain ⟨sz, long⟩ : ∃ sz : Nat → Int, Long (lo.sizes ++ hi.sizes) r sz H := by
    classical
    refine ⟨fun y => if h : ∃ ys : List Int, Cell H (r y) ys then (h.choose.length : Int) else 0, fun y hy => ?_⟩
    have := (h.refs y (by simpa using List.all_eq_true.mp (quiet (List.ne_nil_of_mem hy)).2 y hy)).1
    exact ⟨this.choose, this.choose_spec, by simp only [this, ↓reduceDIte]⟩
  suffices ∀ (n : Nat) (s : σ) (K : Heap V), (hi.at sz (env s) + 1 - lo.at sz (env s)).toNat ≤ n → Grows F H K →
      Long (lo.sizes ++ hi.sizes) r sz K → Good F K R (forIn Lean.Loop.mk s fun _ s => do
        if ← c.runBool T (env s) r w then
          body.run T w (ForInStep σ) { next := fun e => pure (.yield (mk s e)), stop := fun e => pure (.done (mk' s e)), out := o s } (env s) r
        else return .done (dn s)) from this _ s H (Nat.le_refl _) (.refl H) long
  have step (s : σ) (K : Heap V) (g : Grows F H K) (l : Long (lo.sizes ++ hi.sizes) r sz K)
      (next : ∀ (s' : σ) (K : Heap V), Grows F H K → Long (lo.sizes ++ hi.sizes) r sz K →
        (hi.at sz (env s') + 1 - lo.at sz (env s')).toNat < (hi.at sz (env s) + 1 - lo.at sz (env s)).toNat →
        Good F K R (forIn Lean.Loop.mk s' fun _ s => do
          if ← c.runBool T (env s) r w then
            body.run T w (ForInStep σ) { next := fun e => pure (.yield (mk s e)), stop := fun e => pure (.done (mk' s e)), out := o s } (env s) r
          else return .done (dn s))) :
      Good F K R (forIn Lean.Loop.mk s fun _ s => do
        if ← c.runBool T (env s) r w then
          body.run T w (ForInStep σ) { next := fun e => pure (.yield (mk s e)), stop := fun e => pure (.done (mk' s e)), out := o s } (env s) r
        else return .done (dn s)) := by
    refine Eq.mpr (congrArg (Good F K R) (Lean.Loop.forIn_eq_of_monadTail (m := HeapM V) (l := Lean.Loop.mk) ..)) ?_
    rw [bind_assoc]
    refine ((term_good hT (env s) r w c K .bool (h.grows g) hc hqc).also
      (Q := fun L b => Long (lo.sizes ++ hi.sizes) r sz L ∧
        (b = true → lo.at sz (env s) ≤ hi.at sz (env s) ∧ (pos = true → 1 ≤ hi.at sz (env s)))) fun L b run =>
      ⟨l.of_good (fun ne => term_good (q := true) hT (env s) r w c K .bool (h.grows g).frozen hc fun _ => (quiet ne).1.1.1) run,
        fun e => by
          subst e
          exact pairs_hold hT fl fh c K L (h.grows g).free hc (fun ne => (quiet ne).1.1.1) mem l run⟩).bind fun L b g₁ ⟨_, hL, hb⟩ => ?_
    cases b with
    | false => simpa using good_pure (hRd L s)
    | true =>
      obtain ⟨le, hp⟩ := hb rfl
      simp only [↓reduceIte]
      rw [nears_run (e₀ := env s) hp _ (fun e => pure (.done (mk' s e))) body true 0 (env s) r near ⟨by omega, fun _ _ _ => rfl⟩
        fun _ => ⟨rfl, rfl⟩]
      refine ((ih (P := fun M u => (∀ s', u = .done s' → R M s') ∧ ∀ s', u = .yield s' →
          (hi.at sz (env s') + 1 - lo.at sz (env s')).toNat < (hi.at sz (env s) + 1 - lo.at sz (env s)).toNat)
          L (env s) r ((h.grows g).grows g₁) ⟨by simp [ht], by simp [ht], by simp [ht], by simp [ht], fun _ M e' => ?_,
            fun _ M e' => good_pure ⟨fun s' e => by cases e; exact hR' _ _ _, by simp⟩,
            fun tn M v e' hv => (hoR tn s M v e' hv).imp fun N u hu => ⟨fun s' e => by subst e; exact hu.1, fun s' e => absurd e (hu.2 s')⟩⟩
          hqb).also (Q := fun M _ => Long (lo.sizes ++ hi.sizes) r sz M) fun M u run => hL.of_good (fun ne =>
            ih (q := true) (P := fun _ _ => True) L (env s) r ((h.grows g).grows g₁).frozen ⟨by simp [ht], by simp [ht], by simp [ht], by simp [ht],
              fun _ M e' => ?_, fun _ M e' => good_pure trivial, fun tn M v e' _ => hoT tn _ s M v e'⟩ fun _ => (quiet ne).1.1.2) run).bind
          fun M u g₂ ⟨hu, hM⟩ => ?_
      · simp only [Ends.guard]
        split
        · next n =>
          refine good_pure ⟨by simp, fun s' e => ?_⟩
          cases e
          have eq : ∀ y ∈ lo.vars ++ hi.vars, env (mk s e') y = e' y := fun y hy => by
            rw [henv s e' y (flags y hy)]
            split
            · rfl
            · next out => exact (n.kept y hy out).symm
          rw [at_congr hi fun y hy => eq y (List.mem_append_right _ hy), at_congr lo fun y hy => eq y (List.mem_append_left _ hy)]
          have := n.less
          omega
        · exact good_pure ⟨fun s' e => by cases e; exact hR' _ _ _, by simp⟩
      · simp only [Ends.guard]
        split <;> exact good_pure trivial
      · cases u with
        | done s' => exact good_pure (hu.1 s' rfl)
        | yield s' => exact next s' M ((g.trans g₁).trans g₂) hM (hu.2 s' rfl)
  intro n
  induction n with
  | zero => exact fun s K le g l => step s K g l fun s' _ _ _ lt => absurd lt (by omega)
  | succ n ihn => exact fun s K le g l => step s K g l fun s' M g' l' lt => ihn s' M (by omega) g' l'

/-- What a loop goes over is good when each way to go over it is. -/
theorem over_good (hT : ∀ f g, k.fn? f = some g → (T f).Good g) {e : Env} {r : REnv} {w : WEnv} {i : Nat} {src : Source} {xs : List Slot} {body : Block}
    {δ : Type} {P : Heap V → δ → Prop} (h : Holds F q H k r w) (hs : src.typed k xs body = true) (hq : q = true → src.quiet k = true)
    {known : (α : Type) → List α → (α → Env → Env) → HeapM V δ}
    {live : (β α : Type) → [Storable V (List β)] → Ref (List β) → (Nat → β → α) → (α → Env → Env) → HeapM V δ} {test : (Env → HeapM V Bool) → HeapM V δ}
    (hk : ∀ α ys set K, Grows F H K → Good F K P (known α ys set))
    (hl : src.live = false ∨ ∀ (β α : Type) [Storable V (List β)] (c : Ref (List β)) (item : Nat → β → α) set K, Grows F H K → Good F K P (live β α c item set))
    (hw : ∀ c, src = .during c → Good F H P (test fun e => c.runBool T e r w)) :
    Good F H P (src.over T e r w i known live test) := by
  cases src with
  | during c => exact hw c rfl
  | range n => exact (term_good hT e r w n H .int h hs hq).bind fun K _ g _ => hk _ _ _ K g
  | items a =>
    refine (term_good hT e r w a H .ref h hs hq).bind fun K c g hc => ?_
    obtain ⟨ys, hy⟩ := hc.1
    exact (good_read hy).bind fun L _ g' _ => (hl.resolve_left (by simp [Source.live])) _ _ _ _ _ L (g.trans g')
  | kept a =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    refine (term_good hT e r w a H .ref h hs.1.1 hq).bind fun K c g hc => ?_
    obtain ⟨ys, hy⟩ := hc.1
    exact (good_read hy).bind fun L _ g' _ => hk _ _ _ L (g.trans g')
  | steps a b s =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    simp only [Source.quiet, Bool.and_eq_true] at hq
    refine (term_good hT e r w a H .int h hs.1.1 fun x => (hq x).1.1).bind fun K _ g _ =>
      (term_good hT e r w b K .int (h.grows g) hs.1.2 fun x => (hq x).1.2).bind fun L _ g' _ =>
      (term_good hT e r w s L .int ((h.grows g).grows g') hs.2 fun x => (hq x).2).bind fun M _ g'' _ => ?_
    split
    · exact good_throw ⟨_, .inr (.inl rfl)⟩
    · exact hk _ _ _ M ((g.trans g').trans g'')
  | numbered p xs a =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    simp only [Source.quiet, Bool.and_eq_true] at hq
    refine (term_good hT e r w xs H .ref h hs.1 fun x => (hq x).1).bind fun K c g hc => ?_
    obtain ⟨ys, hy⟩ := hc.1
    exact (good_read hy).bind fun L _ g' _ =>
      (term_good hT e r w a L .int ((h.grows g).grows g') hs.2 fun x => (hq x).2).bind fun M _ g'' _ =>
        (hl.resolve_left (by simp [Source.live])) _ _ _ _ _ M ((g.trans g').trans g'')
  | numberedKept p xs a =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    simp only [Source.quiet, Bool.and_eq_true] at hq
    refine (term_good hT e r w xs H .ref h hs.1.1.1.1 fun x => (hq x).1).bind fun K c g hc => ?_
    obtain ⟨ys, hy⟩ := hc.1
    exact (good_read hy).bind fun L _ g' _ =>
      (term_good hT e r w a L .int ((h.grows g).grows g') hs.1.2 fun x => (hq x).2).bind fun M _ g'' _ =>
        hk _ _ _ M ((g.trans g').trans g'')
  | marks x =>
    obtain ⟨ys, hy⟩ := (h.flags x (by simpa [Source.typed] using hs)).2.1
    exact (good_read hy).bind fun K _ g _ => (hl.resolve_left (by simp [Source.live])) _ _ _ _ _ K g
  | marksKept x =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    obtain ⟨ys, hy⟩ := (h.flags x (by simpa using hs.1.1)).2.1
    exact (good_read hy).bind fun K _ g _ => hk _ _ _ K g

theorem block_good (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    (b : Block) : ∀ {F : Nat → Prop} {q : Bool} {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (t : Place) (k : Known) (H : Heap V) (e : Env) (r : REnv),
      k.fns = fns → Holds F q H k r w → E.Good F q P res t → b.plain = true → b.typed res t k = true →
      (q = true → b.quiet k = true) → Good F H P (b.run T w γ E e r) := by
  have hT' : ∀ k : Known, k.fns = fns → ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro k hk f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  -- A turn of a loop, whatever its state is.
  have turn {F : Nat → Prop} {q : Bool} {i : Nat} {src : Source} {body : Block} (ih : ∀ {F : Nat → Prop} {q : Bool} {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (t : Place) (k : Known)
      (H : Heap V) (e : Env) (r : REnv), k.fns = fns → Holds F q H k r w → E.Good F q P res t → body.plain = true →
      body.typed res t k = true → (q = true → body.quiet k = true) → Good F H P (body.run T w γ E e r))
      {k : Known} {H : Heap V} {r : REnv} (hk : k.fns = fns) (h : Holds F q H k r w) (hp : body.plain = true)
      (ht : body.typed res .turn (src.enter i k) = true) (hq : q = true → body.quiet k = true)
      {σ : Type} (a b : Env → σ) (K : Heap V) (e : Env) (g : Grows F H K) :
      Good F K (fun _ _ => True) (body.run T w σ { next := fun e => pure (a e), stop := fun e => pure (b e) } e r) :=
    ih .turn (src.enter i k) K e r (Source.enter_fns.trans hk) (h.grows g).enter (turn_ends res a b) hp ht
      fun x => (Block.quiet_enter body k _ _).trans (hq x)
  -- The same where the turn may end the function.
  have turnOut {F : Nat → Prop} {q : Bool} {i : Nat} {src : Source} {body : Block} (ih : ∀ {F : Nat → Prop} {q : Bool} {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (t : Place) (k : Known)
      (H : Heap V) (e : Env) (r : REnv), k.fns = fns → Holds F q H k r w → E.Good F q P res t → body.plain = true →
      body.typed res t k = true → (q = true → body.quiet k = true) → Good F H P (body.run T w γ E e r))
      {k : Known} {H : Heap V} {r : REnv} (hk : k.fns = fns) (h : Holds F q H k r w) (hp : body.plain = true)
      (ht : body.typed res .out (src.enter i k) = true) (hq : q = true → body.quiet k = true)
      {σ : Type} (a b c : Env → σ) (K : Heap V) (e : Env) (g : Grows F H K) :
      Good F K (fun K (s : ForInStep (Option res.type × σ)) => (∀ v, s.value.1 = some v → Gives F q K res v) ∧ ∀ u, s = .yield u → u.1 = none) (body.run T w _
        { next := fun e => pure (.yield (none, a e)), stop := fun e => pure (.done (none, b e)), out := leave res c } e r) :=
    ih .out (src.enter i k) K e r (Source.enter_fns.trans hk) (h.grows g).enter (out_ends res a b c) hp ht
      fun x => (Block.quiet_enter body k _ _).trans (hq x)
  have nodup {k : Known} {ns : List Nat} {xs : List Slot} {body : Block} (h : k.keeps ns xs body = true) : (xs.map (·.1)).Nodup := by
    simp only [Known.keeps, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2
  induction b with
  | out res' a =>
    intro F q γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨rfl, rfl⟩, ha⟩ := ht
    have go := hE.out (by simp)
    cases res' with
    | int => exact (term_good (hT' k hk) e r w a H .int h ha hq).bind fun K n _ _ => go K n e trivial
    | ref => exact (term_good (hT' k hk) e r w a H .ref h ha hq).bind fun K n _ hc => go K n e hc
    | bool => exact (term_good (hT' k hk) e r w a H .bool h ha hq).bind fun K n _ _ => go K n e trivial
    | none => exact (good_unit ()).bind fun K n _ _ => go K n e trivial
  | loopOut res' i src xs body rest ihb ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    simp only [Block.plain, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨⟨hn, rfl⟩, ⟨⟨⟨⟨hs, hkp⟩, -⟩, -⟩, hb⟩, ht⟩ := ht
    simp only [Block.run, loopedOut]
    refine over_good (hT' k hk) h hs (fun x => (hq x).1.1) (fun _ _ _ K g =>
      (good_forIn_keep (P := fun K (s : Option res'.type × _) => ∀ v, s.1 = some v → Gives F q K res' v) _ (none, _) _ (fun _ hv => nomatch hv) fun L j s g' => (turnOut ihb hk (h.grows g) hp.1.2 hb (fun x => (hq x).1.2) _ _ _ L _ g').imp fun _ _ h => h.1).bind
        fun L s g' hv => ?_) (.inl hp.1.1) fun c hsrc => by
      subst hsrc
      simp only [Source.typed, Bool.and_eq_true] at hs
      refine (during_good (hT' k hk) (res := res') (t := .out)
        (fun H e r h hE hq => ihb .out (Source.enter i k (.during c)) H e r hk ⟨h.refs, h.rows, h.flags⟩ hE hp.1.2 hb fun x => (Block.quiet_enter body k _ _).trans (hq x))
        hs.1 hs.2 (nodup hkp) (fun x => (hq x).1.1) (fun x => (hq x).1.2) h (by simp) (fun s => load xs s.2 e) (fun _ e => (none, save e xs)) (fun _ e => (none, save e xs)) (fun _ => leave res' fun e => save e xs) (fun s => (none, s.2)) (fun K s => ∀ v, s.1 = some v → Gives F q K res' v)
        (fun s e' y hy => by
          rw [load_save xs hy (nodup hkp)]
          split
          · rfl
          · next out =>
            refine (load_out xs _ e fun m => ?_).symm
            obtain ⟨⟨z, f⟩, mz, rfl⟩ := List.mem_map.mp m
            cases f <;> contradiction) (fun _ _ _ _ hv => nomatch hv) (fun _ _ _ hv => nomatch hv)
        (fun _ s K v e' hv => by
          have : leave (V := V) res' (fun e => save e xs) res' v e' = pure (.done (some v, save e' xs)) := by cases res' <;> rfl
          simp only [this]
          exact good_pure ⟨fun u hu => by cases hu; exact hv, by simp⟩)
        (fun _ F' s K v e' => by
          have : leave (V := V) res' (fun e => save e xs) res' v e' = pure (.done (some v, save e' xs)) := by cases res' <;> rfl
          simp only [this]
          exact good_unit _) _).bind fun L s g' hv => ?_
      rcases s with ⟨v | v, s⟩
      · exact ih t k L _ r hk (h.grows g') hE hp.2 ht fun x => (hq x).2
      · exact hE.out hn L v _ (hv v rfl)
    rcases s with ⟨v | v, s⟩
    · exact ih t k L _ r hk ((h.grows g).grows g') hE hp.2 ht fun x => (hq x).2
    · exact hE.out hn L v _ (hv v rfl)
  | loopElseOut res' i src xs body rest broken ihb ih ihe =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    simp only [Block.plain, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨⟨hn, rfl⟩, ⟨⟨⟨⟨⟨hs, hkp⟩, -⟩, -⟩, hb⟩, ht⟩, he⟩ := ht
    simp only [Block.run, loopedElseOut]
    refine over_good (hT' k hk) h hs (fun x => (hq x).1.1.1) (fun _ _ _ K g =>
      (good_forIn_keep (P := fun K (s : Option res'.type × _) => ∀ v, s.1 = some v → Gives F q K res' v) _ (none, _) _ (fun _ hv => nomatch hv) fun L j s g' => (turnOut ihb hk (h.grows g) hp.1.1.2 hb (fun x => (hq x).1.1.2) _ _ _ L _ g').imp fun _ _ h => h.1).bind
        fun L s g' hv => ?_) (.inl hp.1.1.1) fun c hsrc => by
      subst hsrc
      simp only [Source.typed, Bool.and_eq_true] at hs
      refine (during_good (hT' k hk) (res := res') (t := .out)
        (fun H e r h hE hq => ihb .out (Source.enter i k (.during c)) H e r hk ⟨h.refs, h.rows, h.flags⟩ hE hp.1.1.2 hb fun x => (Block.quiet_enter body k _ _).trans (hq x))
        hs.1 hs.2 (nodup hkp) (fun x => (hq x).1.1.1) (fun x => (hq x).1.1.2) h (by simp) (fun s => loadT xs s.2 e) (fun s e => (none, saveT e (more xs s.2) xs)) (fun _ e => (none, saveT e true xs)) (fun s => leave res' fun e => saveT e (more xs s.2) xs) (fun s => (none, s.2)) (fun K s => ∀ v, s.1 = some v → Gives F q K res' v)
        (fun s e' y hy => by
          rw [loadT_save xs hy (nodup hkp)]
          split
          · rfl
          · next out =>
            refine (loadT_out xs _ e fun m => ?_).symm
            obtain ⟨⟨z, f⟩, mz, rfl⟩ := List.mem_map.mp m
            cases f <;> contradiction) (fun _ _ _ _ hv => nomatch hv) (fun _ _ _ hv => nomatch hv)
        (fun _ s K v e' hv => by
          have : leave (V := V) res' (fun e => saveT e (more xs s.2) xs) res' v e' = pure (.done (some v, saveT e' (more xs s.2) xs)) := by cases res' <;> rfl
          simp only [this]
          exact good_pure ⟨fun u hu => by cases hu; exact hv, by simp⟩)
        (fun _ F' s K v e' => by
          have : leave (V := V) res' (fun e => saveT e (more xs s.2) xs) res' v e' = pure (.done (some v, saveT e' (more xs s.2) xs)) := by cases res' <;> rfl
          simp only [this]
          exact good_unit _) _).bind fun L s g' hv => ?_
      rcases s with ⟨v | v, s⟩
      · simp only [Option.elim_none]
        split
        · exact ihe t k L _ r hk (h.grows g') hE hp.2 he fun x => (hq x).2
        · exact ih t k L _ r hk (h.grows g') hE hp.1.2 ht fun x => (hq x).1.2
      · exact hE.out hn L v _ (hv v rfl)
    rcases s with ⟨v | v, s⟩
    · simp only [Option.elim_none]
      split
      · exact ihe t k L _ r hk ((h.grows g).grows g') hE hp.2 he fun x => (hq x).2
      · exact ih t k L _ r hk ((h.grows g).grows g') hE hp.1.2 ht fun x => (hq x).1.2
    · exact hE.out hn L v _ (hv v rfl)
  | retInt a =>
    intro F q γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
    exact (term_good (hT' k hk) e r w a H .int h ht.2 hq).bind fun K n _ _ => hE.int ht.1.1 ht.1.2 K n
  | retRef a =>
    intro F q γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
    exact (term_good (hT' k hk) e r w a H .ref h ht.2 hq).bind fun K n _ hc => hE.ref ht.1.1 ht.1.2 K n hc
  | retBool a =>
    intro F q γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
    exact (term_good (hT' k hk) e r w a H .bool h ht.2 hq).bind fun K n _ _ => hE.bool ht.1.1 ht.1.2 K n
  | ret =>
    intro F q γ P E t k H e r hk h hE _ ht _
    simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
    exact hE.unit ht.1 ht.2 H
  | raise m => intro F q γ P E t k H e r _ _ _ _ _ _; exact good_throw ⟨m, .inr (.inl rfl)⟩
  | next => intro F q γ P E t k H e r _ _ hE _ ht _; exact hE.next (by simpa [Block.typed] using ht) H e
  | stop => intro F q γ P E t k H e r _ _ hE _ ht _; exact hE.stop (by simpa [Block.typed] using ht) H e
  | set x a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    exact (term_good (hT' k hk) e r w a H .int h ht.1.1.1.1.1 fun x => (hq x).1).bind fun K v g _ =>
      ih t { k with ints := x :: k.ints } K _ r hk ⟨(h.grows g).refs, (h.grows g).rows, (h.grows g).flags⟩ hE hp ht.2
        fun x => (Block.quiet_ints rest k _).trans (hq x).2
  | mark x a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    exact (term_good (hT' k hk) e r w a H .bool h ht.1.1.1.1.1 fun x => (hq x).1).bind fun K v g _ =>
      ih t { k with flags := x :: k.flags } K _ r hk ⟨(h.grows g).refs, (h.grows g).rows, (h.grows g).flags⟩ hE hp ht.2
        fun x => (Block.quiet_flags rest k _).trans (hq x).2
  | bind x a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    refine (term_good (hT' k hk) e r w a H .ref h ht.1.1.1.1.1 fun x => (hq x).1).bind fun K v g hv =>
      ih t { k with refs := x :: k.refs } K _ _ hk ⟨fun y hy => ?_, (h.grows g).rows, fun y hy => ?_⟩ hE hp ht.2
        fun x => (Block.quiet_refs rest k _).trans (hq x).2
    · by_cases e : y = x
      · simpa [Lists.REnv.set, e] using hv
      · simpa [Lists.REnv.set, e] using (h.grows g).refs y ((List.mem_cons.mp hy).resolve_left e)
    · have e : y ≠ x := by rintro rfl; simp at ht hy; exact ht.1.2 hy
      simpa [Lists.REnv.set, e] using (h.grows g).flags y hy
  | push xs a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w xs H .ref h ht.1.1 (by simp)).bind fun K c g hc =>
      (term_good (hT' k hk) e r w a K .int (h.grows g) ht.1.2 (by simp)).bind fun L v g' _ =>
      (good_push (hc.grows g') v).bind fun M _ g'' _ =>
        ih t k M e r hk (((h.grows g).grows g').grows g'') hE hp ht.2 (by simp)
  | flagPush x a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    exact (term_good (hT' k hk) e r w a H .bool h ht.1.2 (by simp)).bind fun K v g _ =>
      (good_flagPush ((h.grows g).flags x (by simpa using ht.1.1)) v).bind fun L _ g' _ =>
        ih t k L e r hk ((h.grows g).grows g') hE hp ht.2 (by simp)
  | flagPut x i a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    exact (term_good (hT' k hk) e r w a H .bool h ht.1.1.2 (by simp)).bind fun K v g _ =>
      (term_good (hT' k hk) e r w i K .int (h.grows g) ht.1.2 (by simp)).bind fun L j g' _ =>
      (good_flagStore (((h.grows g).grows g').flags x (by simpa using ht.1.1.1)) j v).bind fun M _ g'' _ =>
        ih t k M e r hk (((h.grows g).grows g').grows g'') hE hp ht.2 (by simp)
  | remove xs a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w xs H .ref h ht.1.1 (by simp)).bind fun K c g hc =>
      (term_good (hT' k hk) e r w a K .int (h.grows g) ht.1.2 (by simp)).bind fun L v g' _ =>
      (good_takeOut (hc.grows g') v).bind fun M _ g'' _ =>
        ih t k M e r hk (((h.grows g).grows g').grows g'') hE hp ht.2 (by simp)
  | put xs i a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w a H .int h ht.1.1.1 (by simp)).bind fun K v g _ =>
      (term_good (hT' k hk) e r w xs K .ref (h.grows g) ht.1.1.2 (by simp)).bind fun L c g' hc =>
      (term_good (hT' k hk) e r w i L .int ((h.grows g).grows g') ht.1.2 (by simp)).bind fun M j g'' _ =>
      (good_store (hc.grows g'') j v).bind fun N _ g₃ _ =>
        ih t k N e r hk ((((h.grows g).grows g').grows g'').grows g₃) hE hp ht.2 (by simp)
  | change o xs i a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w xs H .ref h ht.1.1.1 (by simp)).bind fun K c g hc =>
      (term_good (hT' k hk) e r w i K .int (h.grows g) ht.1.1.2 (by simp)).bind fun L j g' _ => ?_
    obtain ⟨ys, hy⟩ := (hc.grows g').1
    refine (good_read hy).bind fun M zs g'' _ => ?_
    split
    · exact (term_good (hT' k hk) e r w a M .int (((h.grows g).grows g').grows g'') ht.1.2 (by simp)).bind fun N v g₃ _ =>
        (good_store (((hc.grows g').grows g'').grows g₃) j _).bind fun O _ g₄ _ =>
          ih t k O e r hk (((((h.grows g).grows g').grows g'').grows g₃).grows g₄) hE hp ht.2 (by simp)
    · exact good_index _
  | call g f as rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    obtain ⟨fn, hr, hg, ha⟩ := call_fit (F := F) (H := H) (e := e) (r := r) (w := w) (hT' k hk) ht.1 (fun x => (hq x).1.1)
      fun ts hts => term_good (hT' k hk) e r w as H (.args ts) h hts fun x => (hq x).1.2
    have key := fun K vs => hg F K vs
    rw [hr] at key
    cases g <;> exact ha.bind fun K vs g' hv => (key K vs hv).bind fun L _ g'' _ =>
      ih t k L e r hk ((h.grows g').grows g'') hE hp ht.2 fun x => (hq x).2
  | drop a rest ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    exact (term_good (hT' k hk) e r w a H .int h ht.1 fun x => (hq x).1).bind fun K v g _ =>
      ih t k K e r hk (h.grows g) hE hp ht.2 fun x => (hq x).2
  | ite c a b iha ihb =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    simp only [Block.plain, Bool.and_eq_true] at hp
    refine (term_good (hT' k hk) e r w c H .bool h ht.1.1 fun x => (hq x).1.1).bind fun K v g _ => ?_
    split
    · exact iha t k K e r hk (h.grows g) hE hp.1 ht.1.2 fun x => (hq x).1.2
    · exact ihb t k K e r hk (h.grows g) hE hp.2 ht.2 fun x => (hq x).2
  | loop i src xs body rest ihb ih =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    obtain ⟨⟨⟨⟨⟨hs, hkp⟩, -⟩, -⟩, hb⟩, ht⟩ := ht
    have other (nl : src.live = false) (nw : ∀ c, src = .during c → _) (hp : body.plain = true ∧ rest.plain = true) :
        Good F H P (looped T e r w i src xs (fun γ E e => body.run T w γ E e r) fun e => rest.run T w γ E e r) :=
      over_good (hT' k hk) h hs (fun x => (hq x).1.1) (fun _ _ _ K g =>
        (good_forIn _ _ _ fun L j s g' => turn ihb hk (h.grows g) hp.1 hb (fun x => (hq x).1.2) _ _ L _ g').bind fun L s g' _ =>
          ih t k L _ r hk ((h.grows g).grows g') hE hp.2 ht fun x => (hq x).2) (.inl nl) nw
    cases src with
    | items a | numbered p l a | marks x => simp [Block.plain] at hp
    | steps a b s | numberedKept p l a | marksKept x => exact other rfl (by simp) (by simpa [Block.plain] using hp)
    | during c =>
      simp only [Block.plain, Bool.and_eq_true] at hp
      simp only [Source.typed, Bool.and_eq_true] at hs
      exact (during_good (hT' k hk) (res := res) (t := .turn)
        (fun H e r h hE hq => ihb .turn (Source.enter i k (.during c)) H e r hk ⟨h.refs, h.rows, h.flags⟩ hE hp.1 hb fun x => (Block.quiet_enter body k _ _).trans (hq x))
        hs.1 hs.2 (nodup hkp) (fun x => (hq x).1.1) (fun x => (hq x).1.2) h (by simp) (fun s => load xs s e) (fun _ e => save e xs) (fun _ e => save e xs) (fun _ _ _ _ => misuse) id (fun _ _ => True)
        (fun s e' y hy => by
          rw [load_save xs hy (nodup hkp)]
          split
          · rfl
          · next out =>
            refine (load_out xs _ e fun m => ?_).symm
            obtain ⟨⟨z, f⟩, mz, rfl⟩ := List.mem_map.mp m
            cases f <;> contradiction) (fun _ _ _ => trivial) (fun _ _ => trivial) (by simp) (by simp) _).bind fun L s g' _ =>
          ih t k L _ r hk (h.grows g') hE hp.2 ht fun x => (hq x).2
    | range n =>
      simp only [Block.plain, Bool.and_eq_true] at hp
      exact (term_good (hT' k hk) e r w n H .int h hs fun x => (hq x).1.1).bind fun K n g _ =>
        (good_forIn _ _ _ fun L j s g' => turn ihb hk (h.grows g) hp.1 hb (fun x => (hq x).1.2) _ _ L _ g').bind fun L s g' _ =>
          ih t k L _ r hk ((h.grows g).grows g') hE hp.2 ht fun x => (hq x).2
    | kept a =>
      simp only [Block.plain, Bool.and_eq_true] at hp
      simp only [Source.typed, Bool.and_eq_true] at hs
      refine (term_good (hT' k hk) e r w a H .ref h hs.1.1 fun x => (hq x).1.1).bind fun K c g hc => ?_
      obtain ⟨ys, hy⟩ := hc.1
      exact (good_read hy).bind fun L zs g₁ _ =>
        (good_forIn _ _ _ fun M j s g' => turn ihb hk ((h.grows g).grows g₁) hp.1 hb (fun x => (hq x).1.2) _ _ M _ g').bind
          fun M s g' _ => ih t k M _ r hk (((h.grows g).grows g₁).grows g') hE hp.2 ht fun x => (hq x).2
  | loopElse i src xs body rest broken ihb ih ihe =>
    intro F q γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    obtain ⟨⟨⟨⟨⟨⟨hs, hkp⟩, -⟩, -⟩, hb⟩, ht⟩, he⟩ := ht
    have other (nl : src.live = false) (nw : ∀ c, src = .during c → _)
        (hp : (body.plain = true ∧ rest.plain = true) ∧ broken.plain = true) :
        Good F H P (loopedElse T e r w i src xs (fun γ E e => body.run T w γ E e r) (fun e => rest.run T w γ E e r)
          fun e => broken.run T w γ E e r) :=
      over_good (hT' k hk) h hs (fun x => (hq x).1.1.1) (fun _ _ _ K g =>
        (good_forIn _ _ _ fun L j s g' => turn ihb hk (h.grows g) hp.1.1 hb (fun x => (hq x).1.1.2) _ _ L _ g').bind fun L s g' _ => by
          split
          · exact ihe t k L _ r hk ((h.grows g).grows g') hE hp.2 he fun x => (hq x).2
          · exact ih t k L _ r hk ((h.grows g).grows g') hE hp.1.2 ht fun x => (hq x).1.2) (.inl nl) nw
    cases src with
    | items a | numbered p l a | marks x => simp [Block.plain] at hp
    | steps a b s | numberedKept p l a | marksKept x => exact other rfl (by simp) (by simpa [Block.plain] using hp)
    | during c =>
      simp only [Block.plain, Bool.and_eq_true] at hp
      simp only [Source.typed, Bool.and_eq_true] at hs
      refine (during_good (hT' k hk) (res := res) (t := .turn)
        (fun H e r h hE hq => ihb .turn (Source.enter i k (.during c)) H e r hk ⟨h.refs, h.rows, h.flags⟩ hE hp.1.1 hb fun x => (Block.quiet_enter body k _ _).trans (hq x))
        hs.1 hs.2 (nodup hkp) (fun x => (hq x).1.1.1) (fun x => (hq x).1.1.2) h (by simp) (fun s => loadT xs s e) (fun s e => saveT e (more xs s) xs) (fun _ e => saveT e true xs) (fun _ _ _ _ => misuse) id (fun _ _ => True)
        (fun s e' y hy => by
          rw [loadT_save xs hy (nodup hkp)]
          split
          · rfl
          · next out =>
            refine (loadT_out xs _ e fun m => ?_).symm
            obtain ⟨⟨z, f⟩, mz, rfl⟩ := List.mem_map.mp m
            cases f <;> contradiction) (fun _ _ _ => trivial) (fun _ _ => trivial) (by simp) (by simp) _).bind fun L s g' _ => ?_
      split
      · exact ihe t k L _ r hk (h.grows g') hE hp.2 he fun x => (hq x).2
      · exact ih t k L _ r hk (h.grows g') hE hp.1.2 ht fun x => (hq x).1.2
    | range n =>
      simp only [Block.plain, Bool.and_eq_true] at hp
      refine (term_good (hT' k hk) e r w n H .int h hs fun x => (hq x).1.1.1).bind fun K n g _ =>
        (good_forIn _ _ _ fun L j s g' => turn ihb hk (h.grows g) hp.1.1 hb (fun x => (hq x).1.1.2) _ _ L _ g').bind fun L s g' _ => ?_
      split
      · exact ihe t k L _ r hk ((h.grows g).grows g') hE hp.2 he fun x => (hq x).2
      · exact ih t k L _ r hk ((h.grows g).grows g') hE hp.1.2 ht fun x => (hq x).1.2
    | kept a =>
      simp only [Block.plain, Bool.and_eq_true] at hp
      simp only [Source.typed, Bool.and_eq_true] at hs
      refine (term_good (hT' k hk) e r w a H .ref h hs.1.1 fun x => (hq x).1.1.1).bind fun K c g hc => ?_
      obtain ⟨ys, hy⟩ := hc.1
      refine (good_read hy).bind fun L zs g₁ _ =>
        (good_forIn _ _ _ fun M j s g' => turn ihb hk ((h.grows g).grows g₁) hp.1.1 hb (fun x => (hq x).1.1.2) _ _ M _ g').bind
          fun M s g' _ => ?_
      split
      · exact ihe t k M _ r hk (((h.grows g).grows g₁).grows g') hE hp.2 he fun x => (hq x).2
      · exact ih t k M _ r hk (((h.grows g).grows g₁).grows g') hE hp.1.2 ht fun x => (hq x).1.2

theorem slot_fit {args : List Arg} {ts : List Ty} (h : List.Forall₂ (Fit F q H) args ts) {x : Nat} {t : Ty}
    (hx : x ∈ Lists.slots t ts) : ∃ a, args[x]? = some a ∧ Fit F q H a t := by
  replace hx : ts[x]? = some t := by simpa [Lists.slots] using (List.mem_filter.mp hx).2
  induction h generalizing x with
  | nil => simp at hx
  | cons a _ ih =>
    cases x with
    | zero => obtain rfl : _ = t := by simpa using hx
              exact ⟨_, rfl, a⟩
    | succ x => simpa using ih (by simpa using hx)

/-- One function, whatever does the work of those that it calls. -/
theorem fn_good (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) (fn : Fn)
    (hp : fn.plain = true) (ht : fn.typed fns = true) : (fn.meaning T).Good fn := by
  intro F H args hargs
  have start : Holds F false H ⟨Lists.slots .int fn.params, Lists.slots .bool fn.params, Lists.slots .ints fn.params, Lists.slots .rows fn.params, fns, Lists.slots .flags fn.params⟩
      (argRefs args) (argRows args) := by
    constructor <;> intro x hx <;> obtain ⟨a, ha, hf⟩ := slot_fit hargs hx <;> cases a <;> simp only [Fit] at hf
    · simpa [argRefs, ha] using hf
    · simpa [argRows, ha] using hf
    · simpa [argRefs, ha, flagRef] using hf
  simp only [Fn.typed, hp, ↓reduceIte] at ht
  have go {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (hE : E.Good F false P fn.res .top) :=
    block_good fns hT fn.body .top _ H (argInts args) (argRefs args) rfl start hE hp ht (by simp)
  cases hr : fn.res <;> rw [hr] at go <;> refine go ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_⟩ <;> simp [result, Res.same, Gives]
  all_goals first | exact fun _ => ⟨good_unit _, good_unit _⟩ | exact fun _ _ => good_unit _ | exact fun _ => good_unit _ |
    exact fun _ _ h => good_pure h

theorem table_good : ∀ (fns : List Fn), typed fns = true →
    ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (table (V := V) fns f).Good g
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
  int as := do if List.Forall₂ (Fit (fun _ => False) false (← get)) as fn.params then m.int as else misuse
  ref as := do if List.Forall₂ (Fit (fun _ => False) false (← get)) as fn.params then m.ref as else misuse
  bool as := do if List.Forall₂ (Fit (fun _ => False) false (← get)) as fn.params then m.bool as else misuse
  unit as := do if List.Forall₂ (Fit (fun _ => False) false (← get)) as fn.params then m.unit as else misuse

theorem Fit.thaw {a : Arg} {t : Ty} (h : Fit F false H a t) : Fit (fun _ => False) false H a t := by
  cases a <;> cases t <;> simp only [Fit] at h ⊢
  · exact ⟨h.1, .inr id⟩
  · exact ⟨h.1, h.2.imp fun _ hr => ⟨hr.1, fun c hc => ⟨(hr.2 c hc).1, .inr id⟩⟩⟩
  · exact ⟨h.1, h.2.1, .inr id⟩

theorem guard_good {m : Meaning V} {fn : Fn} (h : m.Good fn) : (guard fn m).Good fn := by
  intro F H args ok
  have := h F H args ok
  have ok' : List.Forall₂ (Fit (fun _ => False) false H) args fn.params := ok.imp fun _ _ => Fit.thaw
  have look {γ : Type} (f : Heap V → HeapM V γ) : runFrom (get >>= f) H = runFrom (f H) H := rfl
  revert this
  cases fn.res <;> intro this fr <;> replace this := this fr <;>
    (simp only [guard]; rw [look]; simpa only [ok', ↓reduceIte] using this)

/-- No inner call is made with an argument that has not the type of its parameter: with every function of the file guarded,
a function that is given what it declares never ends with a `misuse`. One with a loop that may not end makes no inner call. -/
theorem inner_arguments {before : List Fn} {fn : Fn} (hp : fn.plain = true) (ht : typed (fn :: before) = true) :
    (fn.meaning (V := V) fun f => match (Known.mk [] [] [] [] before []).fn? f with
      | some g => guard g (table before f) | none => table before f).Good fn := by
  simp only [typed, Bool.and_eq_true] at ht
  refine fn_good before (fun f g hg => ?_) fn hp ht.1
  simp only [hg]
  exact guard_good (table_good before ht.2 f g hg)

theorem misuse_not_allowed : ¬ Allowed (.Raise "TypeError" "argument outside of the declared types") := by
  rintro ⟨m, h | h | h | h⟩ <;> injection h with h <;> exact absurd h (by decide)

/-! ## The items before the first turn, and the items of each turn -/

theorem elim_bind {α β δ : Type} (o : Option α) (a : HeapM V β) (g : α → HeapM V β) (f : β → HeapM V δ) :
    o.elim a g >>= f = o.elim (a >>= f) fun v => g v >>= f := by cases o <;> rfl

/-- What comes after a block may as well come at each of its ends. -/
theorem run_bind {w : WEnv} {γ δ : Type} (f : γ → HeapM V δ) (b : Block) : ∀ (E : Ends V γ) (e : Env) (r : REnv),
    b.run T w γ E e r >>= f = b.run T w δ
      { int := fun n => E.int n >>= f, ref := fun c => E.ref c >>= f, bool := fun b => E.bool b >>= f, unit := E.unit >>= f,
        next := fun e => E.next e >>= f, stop := fun e => E.stop e >>= f, out := fun r v e => E.out r v e >>= f } e r := by
  induction b with
  | loop i src xs body k _ ih => intro E e r; cases src <;> simp only [Block.run, looped, Source.over, bind_assoc, Lists.ite_bind, Lists.throw_bind, ih]
  | loopElse i src xs body k broken _ ih ihe =>
    intro E e r
    cases src <;> simp only [Block.run, loopedElse, Source.over, bind_assoc, Lists.ite_bind, Lists.throw_bind, ih, ihe]
  | loopOut res i src xs body k _ ih =>
    intro E e r; cases src <;> simp only [Block.run, loopedOut, Source.over, bind_assoc, Lists.ite_bind, Lists.throw_bind, elim_bind, ih]
  | loopElseOut res i src xs body k broken _ ih ihe =>
    intro E e r
    cases src <;> simp only [Block.run, loopedElseOut, Source.over, bind_assoc, Lists.ite_bind, Lists.throw_bind, elim_bind, ih, ihe]
  | call res g as k ih => intro E e r; cases res <;> simp only [Block.run, bind_assoc, ih]
  | raise m => intro E e r; simp only [Block.run, Lists.throw_bind]
  | _ => intro E e r; simp only [Block.run, bind_assoc, Lists.ite_bind, Lists.throw_bind, *]

/-- The state of the loop with the number of the turn. -/
def tup (n : Nat) : (xs : List Slot) → Slots xs → Tup Nat xs
  | [], _ => n
  | [(_, false)], v => (v, n) | [(_, true)], v => (v, n)
  | (_, false) :: y :: xs, s => (s.1, tup n (y :: xs) s.2) | (_, true) :: y :: xs, s => (s.1, tup n (y :: xs) s.2)
def mapT {B C : Type} (f : B → C) : (xs : List Slot) → Tup B xs → Tup C xs
  | [], b => f b | (_, false) :: xs, s => (s.1, mapT f xs s.2) | (_, true) :: xs, s => (s.1, mapT f xs s.2)

theorem tup_save (n : Nat) (e : Env) : ∀ xs, tup n xs (save e xs) = saveT e n xs
  | [] => rfl | [(_, false)] => rfl | [(_, true)] => rfl
  | (_, false) :: y :: xs => congrArg (Prod.mk _) (tup_save n e (y :: xs))
  | (_, true) :: y :: xs => congrArg (Prod.mk _) (tup_save n e (y :: xs))
theorem loadT_tup (n : Nat) : ∀ (xs : List Slot) s (e : Env), loadT xs (tup n xs s) e = load xs s e
  | [], _, _ => rfl | [(_, false)], _, _ => rfl | [(_, true)], _, _ => rfl
  | (_, false) :: y :: xs, s, e => loadT_tup n (y :: xs) s.2 _
  | (_, true) :: y :: xs, s, e => loadT_tup n (y :: xs) s.2 _
theorem more_tup (n : Nat) : ∀ xs s, more xs (tup n xs s) = n
  | [], _ => rfl | [(_, false)], _ => rfl | [(_, true)], _ => rfl
  | (_, false) :: y :: xs, s => more_tup n (y :: xs) s.2
  | (_, true) :: y :: xs, s => more_tup n (y :: xs) s.2
section
variable {B C : Type} (f : B → C)
theorem mapT_save (e : Env) (b : B) : ∀ xs : List Slot, mapT f xs (saveT e b xs) = saveT e (f b) xs
  | [] => rfl
  | (_, false) :: xs => congrArg (Prod.mk _) (mapT_save e b xs) | (_, true) :: xs => congrArg (Prod.mk _) (mapT_save e b xs)
theorem loadT_map : ∀ xs s e, loadT xs (mapT f xs s) e = loadT xs s e
  | [], _, _ => rfl | (_, false) :: xs, s, _ => loadT_map xs s.2 _ | (_, true) :: xs, s, _ => loadT_map xs s.2 _
theorem more_map : ∀ xs s, more xs (mapT f xs s) = f (more xs s)
  | [], _ => rfl | (_, false) :: xs, s => more_map xs s.2 | (_, true) :: xs, s => more_map xs s.2
end

/-- A loop that asks at each turn for the item, and one over the items of the start: the same when no turn changes
the list. `tup n` adds the number of the turn to the state, and `I` is what each turn keeps of it. -/
theorem live_eq_kept_of {σ τ α : Type} {ι : Type} [Storable V (List ι)] {c : Ref (List ι)} {ys : List ι} (item : Nat → ι → α) {zs : List α}
    (hz : ∀ n, zs[n]? = ys[n]?.map (item n)) {turn : α → σ → HeapM V (ForInStep σ)}
    {step : Unit → τ → HeapM V (ForInStep τ)} (tup : Nat → σ → τ) (live : τ → HeapM V β) (kept : σ → HeapM V β)
    (I : σ → Prop) (hstep : ∀ n s, I s → step () (tup n s) = readRef c >>= fun ys => match ys[n]?.map (item n) with
      | none => pure (.done (tup n s))
      | some j => turn j s >>= fun
        | .yield s => pure (.yield (tup (n + 1) s))
        | .done s => pure (.done (tup (n + 1) s)))
    (rest : ∀ n s, live (tup n s) = kept s)
    (P : Heap V → Prop) (hc : ∀ H, P H → Cell H c ys)
    (same : ∀ (H K : Heap V) j s t, P H → I s → runFrom (turn j s) H = (.ok t, K) → P K ∧ ∀ s, t = .yield s → I s) :
    ∀ (n : Nat) (H : Heap V) (s : σ), n ≤ ys.length → P H → I s →
      runFrom (forIn Lean.Loop.mk (tup n s) step >>= live) H = runFrom (forIn (zs.drop n) s turn >>= kept) H := by
  intro n H s hn h hi
  have unroll (n : Nat) (s : σ) (hi : I s) : forIn Lean.Loop.mk (tup n s) step = readRef c >>= fun ys => match ys[n]?.map (item n) with
      | none => pure (tup n s)
      | some j => turn j s >>= fun
        | .yield s => forIn Lean.Loop.mk (tup (n + 1) s) step
        | .done s => pure (tup (n + 1) s) := by
    refine (Lean.Loop.forIn_eq_of_monadTail (m := HeapM V) (l := Lean.Loop.mk) (b := tup n s) (f := step)).trans ?_
    rw [hstep n s hi, bind_assoc]
    refine bind_congr fun ys => ?_
    cases ys[n]?.map (item n) with
    | none => simp
    | some j =>
      simp only [bind_assoc]
      refine bind_congr fun t => ?_
      cases t
      · simp
      · simp; rfl
  rw [unroll n s hi, bind_assoc, runFrom_bind (read_cell (hc H h))]
  have len : zs.length = ys.length := by
    refine Nat.le_antisymm ?_ ?_
    · have := hz ys.length; simp at this; exact this
    · have := hz zs.length; simp at this; exact this
  induction k : ys.length - n generalizing n H s with
  | zero =>
    obtain rfl : n = ys.length := by omega
    simp [rest, ← len]
  | succ k ih =>
    have lt : n < ys.length := by omega
    have lt' : n < zs.length := len ▸ lt
    rw [← hz n, List.getElem?_eq_getElem lt', List.drop_eq_getElem_cons lt', List.forIn_cons]
    simp only [bind_assoc]
    rcases e : runFrom (turn zs[n] s) H with ⟨y | t, K⟩
    · rw [runFrom_error e, runFrom_error e]
    · rw [runFrom_bind e, runFrom_bind e]
      cases t with
      | done s => simp [rest]
      | yield s =>
        have ⟨hK, hI⟩ := same H K _ _ _ h hi e
        simp only
        rw [unroll (n + 1) s (hI s rfl), bind_assoc, runFrom_bind (read_cell (hc K hK))]
        exact ih (n + 1) K s (by omega) hK (hI s rfl) (by omega)

theorem live_eq_kept {σ τ α : Type} {ι : Type} [Storable V (List ι)] {c : Ref (List ι)} {ys : List ι} (item : Nat → ι → α) {zs : List α}
    (hz : ∀ n, zs[n]? = ys[n]?.map (item n)) {turn : α → σ → HeapM V (ForInStep σ)}
    {step : Unit → τ → HeapM V (ForInStep τ)} (tup : Nat → σ → τ) (live : τ → HeapM V β) (kept : σ → HeapM V β)
    (hstep : ∀ n s, step () (tup n s) = readRef c >>= fun ys => match ys[n]?.map (item n) with
      | none => pure (.done (tup n s))
      | some j => turn j s >>= fun
        | .yield s => pure (.yield (tup (n + 1) s))
        | .done s => pure (.done (tup (n + 1) s)))
    (rest : ∀ n s, live (tup n s) = kept s)
    (P : Heap V → Prop) (hc : ∀ H, P H → Cell H c ys)
    (same : ∀ (H K : Heap V) j s t, P H → runFrom (turn j s) H = (.ok t, K) → P K)
    (n : Nat) (H : Heap V) (s : σ) (hn : n ≤ ys.length) (h : P H) :
    runFrom (forIn Lean.Loop.mk (tup n s) step >>= live) H = runFrom (forIn (zs.drop n) s turn >>= kept) H :=
  live_eq_kept_of item hz tup live kept (fun _ => True) (fun n s _ => hstep n s) rest P hc
    (fun H K j s t h _ e => ⟨same H K j s t h e, fun _ _ => trivial⟩) n H s hn h trivial

/-- The body of a loop that may be read as one over the items of the start leaves every list as it is. -/
theorem quiet_turn (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {src : Source} {body : Block} {σ : Type} {a b : Env → σ} {k : Known} {r : REnv} (hk : k.fns = fns) (hq : body.quiet k = true)
    (hp : body.plain = true) (ht : body.typed res .turn (src.enter i k) = true) {ι : Type} [Storable V (List ι)] {c : Ref (List ι)}
    {ys : List ι} (e : Env) (s : σ) (K : Heap V) (h : Holds (fun _ => False) false H k r w) (hc : Cell H c ys)
    (run : runFrom (body.run T w σ { next := fun e => pure (a e), stop := fun e => pure (b e) } e r) H = (.ok s, K)) :
    Holds (fun _ => False) false K k r w ∧ Cell K c ys := by
  have ⟨v, hv, hx⟩ := hc
  have good := block_good (F := (· = c.addr)) (q := true) (P := fun _ _ => True) fns hT body .turn (src.enter i k) H e r
    (Source.enter_fns.trans hk) h.frozen.enter (turn_ends res a b) hp ht fun _ => (Block.quiet_enter body k _ _).trans hq
  have := good fun x hx => by
    rcases Nat.lt_or_ge x H.next with lt | ge
    · exact lt
    · rw [← hx, H.wf x ge] at hv; simp at hv
  rw [run] at this
  exact ⟨h.grows ⟨this.1.ints, this.1.rows, this.1.next, by simp, this.1.flags⟩, v, (this.1.same _ rfl).trans hv, hx⟩

/-- A term that is `quiet` leaves every list as it is. -/
theorem quiet_term {k : Known} (hT : ∀ f g, k.fn? f = some g → (T f).Good g) {e : Env} {r : REnv} {w : WEnv} {a : Term} {K L : Heap V}
    {c : Ref (List Int)} {ys : List Int} {v : Int} (h : Holds (fun _ => False) false K k r w) (ht : a.is k .int = true)
    (hq : a.quiet k = true) (hc : Cell K c ys) (run : runFrom (a.runInt T e r w) K = (.ok v, L)) :
    Holds (fun _ => False) false L k r w ∧ Cell L c ys := by
  have ⟨v, hv, hx⟩ := hc
  have := term_good (F := (· = c.addr)) (q := true) hT e r w a K .int
    h.frozen ht (fun _ => hq) fun x hx => by
    rcases Nat.lt_or_ge x K.next with lt | ge
    · exact lt
    · rw [← hx, K.wf x ge] at hv; simp at hv
  rw [run] at this
  exact ⟨h.grows ⟨this.1.ints, this.1.rows, this.1.next, by simp, this.1.flags⟩, v, (this.1.same _ rfl).trans hv, hx⟩

/-- The loop over the items of the start does what the loop does that asks for the item at each turn, as Python's: on every
heap where the check holds, whatever aliases there are. -/
theorem kept_is_live (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {a : Term} {xs : List Slot} {body rest : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env} {r : REnv}
    (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loop i (.kept a) xs body rest).typed res t k = true) :
    runFrom ((Block.loop i (.kept a) xs body rest).run T w γ E e r) H =
      runFrom ((Block.loop i (.items a) xs body rest).run T w γ E e r) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨ht, hq⟩, hp⟩, -⟩, -⟩, -⟩, hb⟩, -⟩ := ht
  simp only [Block.run]
  have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
  rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
  · rw [runFrom_error run, runFrom_error run]
  · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
    rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc), ← tup_save]
    refine (live_eq_kept (fun _ j => j) (fun _ => by simp) (fun n s => tup n xs s) _ _ (fun n s => ?_) (fun n s => ?_)
      (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
      (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 K _ (Nat.zero_le _) ⟨h.grows g, hc⟩).symm
    · refine bind_congr fun ys => ?_
      rw [more_tup]
      cases ys[n]? with
      | none => rfl
      | some j => simp only [run_bind, pure_bind, loadT_tup, tup_save]; rfl
    · rw [loadT_tup]

/-- The same for a loop with an `else`. -/
theorem kept_is_live_else (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {a : Term} {xs : List Slot} {body rest broken : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env} {r : REnv}
    (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loopElse i (.kept a) xs body rest broken).typed res t k = true) :
    runFrom ((Block.loopElse i (.kept a) xs body rest broken).run T w γ E e r) H =
      runFrom ((Block.loopElse i (.items a) xs body rest broken).run T w γ E e r) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht, hq⟩, hp⟩, -⟩, -⟩, -⟩, hb⟩, -⟩, -⟩ := ht
  simp only [Block.run]
  have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
  rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
  · rw [runFrom_error run, runFrom_error run]
  · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
    rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc),
      ← mapT_save (fun b => (b, (0 : Nat)))]
    refine (live_eq_kept (fun _ j => j) (fun _ => by simp) (fun n s => mapT (fun b => (b, n)) xs s) _ _ (fun n s => ?_) (fun n s => ?_)
      (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
      (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 K _ (Nat.zero_le _) ⟨h.grows g, hc⟩).symm
    · refine bind_congr fun ys => ?_
      simp only [more_map]
      cases ys[n]? with
      | none => rfl
      | some j => simp only [run_bind, pure_bind, loadT_map, mapT_save]; rfl
    · simp only [loadT_map, more_map]
/-- The pairs of the start are the pairs that `enumerate` gives at each turn, as `kept_is_live`. -/
theorem numbered_is_live (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i p : Nat} {a n : Term} {xs : List Slot} {body rest : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env}
    {r : REnv} (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loop i (.numberedKept p a n) xs body rest).typed res t k = true) :
    runFrom ((Block.loop i (.numberedKept p a n) xs body rest).run T w γ E e r) H =
      runFrom ((Block.loop i (.numbered p a n) xs body rest).run T w γ E e r) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hq⟩, hp⟩, hn⟩, hnq⟩, -⟩, -⟩, -⟩, hb⟩, -⟩ := ht
  simp only [Block.run, looped, Source.over]
  have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
  rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
  · rw [runFrom_error run, runFrom_error run]
  · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
    rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc)]
    rcases runN : runFrom (n.runInt T e r w) K with ⟨x | v, L⟩
    · rw [runFrom_error runN, runFrom_error runN]
    · obtain ⟨hL, hcL⟩ := quiet_term hT' (h.grows g) hn hnq hc runN
      rw [runFrom_bind runN, runFrom_bind runN, ← tup_save]
      refine (live_eq_kept (fun n x => (v + (n : Int), x)) (numbered_get ys v) (fun n s => tup n xs s) _ _ (fun n s => ?_) (fun n s => ?_)
        (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
        (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 L _ (Nat.zero_le _) ⟨hL, hcL⟩).symm
      · refine bind_congr fun ys => ?_
        rw [more_tup]
        cases ys[n]? with
        | none => rfl
        | some j => simp only [run_bind, pure_bind, loadT_tup, tup_save]; rfl
      · rw [loadT_tup]

/-- The same for a loop with an `else`. -/
theorem numbered_is_live_else (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i p : Nat} {a n : Term} {xs : List Slot} {body rest broken : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env}
    {r : REnv} (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loopElse i (.numberedKept p a n) xs body rest broken).typed res t k = true) :
    runFrom ((Block.loopElse i (.numberedKept p a n) xs body rest broken).run T w γ E e r) H =
      runFrom ((Block.loopElse i (.numbered p a n) xs body rest broken).run T w γ E e r) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hq⟩, hp⟩, hn⟩, hnq⟩, -⟩, -⟩, -⟩, hb⟩, -⟩, -⟩ := ht
  simp only [Block.run, loopedElse, Source.over]
  have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
  rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
  · rw [runFrom_error run, runFrom_error run]
  · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
    rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc)]
    rcases runN : runFrom (n.runInt T e r w) K with ⟨x | v, L⟩
    · rw [runFrom_error runN, runFrom_error runN]
    · obtain ⟨hL, hcL⟩ := quiet_term hT' (h.grows g) hn hnq hc runN
      rw [runFrom_bind runN, runFrom_bind runN, ← mapT_save (fun b => (b, (0 : Nat)))]
      refine (live_eq_kept (fun n x => (v + (n : Int), x)) (numbered_get ys v) (fun n s => mapT (fun b => (b, n)) xs s) _ _ (fun n s => ?_) (fun n s => ?_)
        (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
        (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 L _ (Nat.zero_le _) ⟨hL, hcL⟩).symm
      · refine bind_congr fun ys => ?_
        simp only [more_map]
        cases ys[n]? with
        | none => rfl
        | some j => simp only [run_bind, pure_bind, loadT_map, mapT_save]; rfl
      · simp only [loadT_map, more_map]
/-- The same for a list of truth values. -/
theorem marks_is_live (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i x : Nat} {xs : List Slot} {body rest : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env}
    {r : REnv} (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loop i (.marksKept x) xs body rest).typed res t k = true) :
    runFrom ((Block.loop i (.marksKept x) xs body rest).run T w γ E e r) H =
      runFrom ((Block.loop i (.marks x) xs body rest).run T w γ E e r) H := by
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨hx, hq⟩, hp⟩, -⟩, -⟩, -⟩, hb⟩, -⟩ := ht
  obtain ⟨-, ⟨ys, hc⟩, -⟩ := h.flags x (by simpa using hx)
  simp only [Block.run, looped, Source.over]
  rw [runFrom_bind (read_cell hc), runFrom_bind (read_cell hc), ← tup_save]
  refine (live_eq_kept (fun _ x => x) (fun n => by simp) (fun n s => tup n xs s) _ _ (fun n s => ?_) (fun n s => ?_)
    (fun K => Holds (fun _ => False) false K k r w ∧ Cell K (flagRef (r x)) ys) (fun _ h => h.2)
    (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 H _ (Nat.zero_le _) ⟨h, hc⟩).symm
  · refine bind_congr fun ys => ?_
    rw [more_tup]
    cases ys[n]? with
    | none => rfl
    | some j => simp only [run_bind, pure_bind, loadT_tup, tup_save]; rfl
  · rw [loadT_tup]

/-- The same for a loop with an `else`. -/
theorem marks_is_live_else (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i x : Nat} {xs : List Slot} {body rest broken : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env}
    {r : REnv} (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loopElse i (.marksKept x) xs body rest broken).typed res t k = true) :
    runFrom ((Block.loopElse i (.marksKept x) xs body rest broken).run T w γ E e r) H =
      runFrom ((Block.loopElse i (.marks x) xs body rest broken).run T w γ E e r) H := by
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hq⟩, hp⟩, -⟩, -⟩, -⟩, hb⟩, -⟩, -⟩ := ht
  obtain ⟨-, ⟨ys, hc⟩, -⟩ := h.flags x (by simpa using hx)
  simp only [Block.run, loopedElse, Source.over]
  rw [runFrom_bind (read_cell hc), runFrom_bind (read_cell hc), ← mapT_save (fun b => (b, (0 : Nat)))]
  refine (live_eq_kept (fun _ x => x) (fun n => by simp) (fun n s => mapT (fun b => (b, n)) xs s) _ _ (fun n s => ?_) (fun n s => ?_)
    (fun K => Holds (fun _ => False) false K k r w ∧ Cell K (flagRef (r x)) ys) (fun _ h => h.2)
    (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 H _ (Nat.zero_le _) ⟨h, hc⟩).symm
  · refine bind_congr fun ys => ?_
    simp only [more_map]
    cases ys[n]? with
    | none => rfl
    | some j => simp only [run_bind, pure_bind, loadT_map, mapT_save]; rfl
  · simp only [loadT_map, more_map]

/-- `kept`, `numberedKept` and `marksKept` as the lists that they stand for, asked for the item at each turn. -/
def Source.asked : Source → Source | .kept a => .items a | .numberedKept p a n => .numbered p a n | .marksKept x => .marks x | s => s

/-- To go over the items of the start is to ask for each at its turn, when that is so for the list as the source leaves it. -/
theorem over_asked (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {i : Nat}
    {src : Source} {xs : List Slot} {body : Block} {δ : Type} {k : Known} {e : Env} {r : REnv} (hk : k.fns = fns)
    (h : Holds (fun _ => False) false H k r w) (hs : src.typed k xs body = true)
    {known : (α : Type) → List α → (α → Env → Env) → HeapM V δ}
    {live : (β α : Type) → [Storable V (List β)] → Ref (List β) → (Nat → β → α) → (α → Env → Env) → HeapM V δ} {test : (Env → HeapM V Bool) → HeapM V δ}
    (same : body.quiet k = true → body.plain = true → ∀ (β α : Type) [Storable V (List β)] (c : Ref (List β)) (ys : List β) (zs : List α) (item : Nat → β → α) set K,
      (∀ n, zs[n]? = ys[n]?.map (item n)) → Holds (fun _ => False) false K k r w → Cell K c ys →
      runFrom (known α zs set) K = runFrom (live β α c item set) K) :
    runFrom (src.over T e r w i known live test) H = runFrom (src.asked.over T e r w i known live test) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  cases src with
  | range | items | steps | numbered | during | marks => rfl
  | marksKept x =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    obtain ⟨⟨hx, hq⟩, hp⟩ := hs
    simp only [Source.asked, Source.over]
    obtain ⟨-, ⟨ys, hc⟩, -⟩ := h.flags x (by simpa using hx)
    rw [runFrom_bind (read_cell hc), runFrom_bind (read_cell hc)]
    exact same hq hp _ _ _ ys ys _ _ H (fun _ => by simp) h hc
  | kept a =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    obtain ⟨⟨ht, hq⟩, hp⟩ := hs
    simp only [Source.asked, Source.over]
    have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
    rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
    · rw [runFrom_error run, runFrom_error run]
    · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
      rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc)]
      exact same hq hp _ _ c ys ys _ _ K (fun _ => by simp) (h.grows g) hc
  | numberedKept p a n =>
    simp only [Source.typed, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨ht, hq⟩, hp⟩, hn⟩, hnq⟩ := hs
    simp only [Source.asked, Source.over]
    have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
    rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
    · rw [runFrom_error run, runFrom_error run]
    · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
      rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc)]
      rcases runN : runFrom (n.runInt T e r w) K with ⟨x | v, L⟩
      · rw [runFrom_error runN, runFrom_error runN]
      · obtain ⟨hL, hcL⟩ := quiet_term hT' (h.grows g) hn hnq hc runN
        rw [runFrom_bind runN, runFrom_bind runN]
        exact same hq hp _ _ c ys _ _ _ L (numbered_get ys v) hL hcL

/-- `quiet_turn` for a turn that may end the function. -/
theorem quiet_turn_out (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {src : Source} {body : Block} {σ : Type} {a b d : Env → σ} {k : Known} {r : REnv} (hk : k.fns = fns) (hq : body.quiet k = true)
    (hp : body.plain = true) (ht : body.typed res .out (src.enter i k) = true) {ι : Type} [Storable V (List ι)] {c : Ref (List ι)}
    {ys : List ι} (e : Env) (s : ForInStep (Option res.type × σ)) (K : Heap V) (h : Holds (fun _ => False) false H k r w) (hc : Cell H c ys)
    (run : runFrom (body.run T w _
      { next := fun e => pure (.yield (none, a e)), stop := fun e => pure (.done (none, b e)), out := leave res d } e r) H = (.ok s, K)) :
    (Holds (fun _ => False) false K k r w ∧ Cell K c ys) ∧ ∀ u, s = .yield u → u.1 = none := by
  have ⟨v, hv, hx⟩ := hc
  have := block_good (F := (· = c.addr)) (q := true) fns hT body .out (src.enter i k) H e r
    (Source.enter_fns.trans hk) h.frozen.enter (out_ends res a b d) hp ht (fun _ => (Block.quiet_enter body k _ _).trans hq) fun x hx => by
    rcases Nat.lt_or_ge x H.next with lt | ge
    · exact lt
    · rw [← hx, H.wf x ge] at hv; simp at hv
  rw [run] at this
  exact ⟨⟨h.grows ⟨this.1.ints, this.1.rows, this.1.next, by simp, this.1.flags⟩, v, (this.1.same _ rfl).trans hv, hx⟩, this.2.2⟩

/-- `kept_is_live` and `numbered_is_live` for a loop with a `return` in its turns. -/
theorem asked_is_live_out (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res res' : Res}
    {i : Nat} {src : Source} {xs : List Slot} {body rest : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env} {r : REnv}
    (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loopOut res' i src xs body rest).typed res t k = true) :
    runFrom ((Block.loopOut res' i src xs body rest).run T w γ E e r) H =
      runFrom ((Block.loopOut res' i src.asked xs body rest).run T w γ E e r) H := by
  simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨-, rfl⟩, ⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, hb⟩, -⟩ := ht
  simp only [Block.run, loopedOut]
  refine over_asked fns hT hk h hs fun hq hp β α _ c ys zs item set K hz hh hc => ?_
  rw [show ((none : Option res'.type), saveT e (0 : Nat) xs) = (fun n (s : Option res'.type × Slots xs) => (s.1, tup n xs s.2)) 0 (none, save e xs) from
    congrArg (Prod.mk _) (tup_save 0 e xs).symm]
  refine (live_eq_kept_of item hz (fun n s => (s.1, tup n xs s.2)) _ _ (fun s => s.1 = none) (fun n s hs => ?_) (fun n s => ?_)
    (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
    (fun L M j s t ⟨hh, hc⟩ _ run => quiet_turn_out fns hT hk hq hp hb _ t M hh hc run) 0 K _ (Nat.zero_le _) ⟨hh, hc⟩ rfl).symm
  · refine bind_congr fun ys => ?_
    simp only [more_tup]
    cases ys[n]?.map (item n) with
    | none => simp only [hs]
    | some j =>
      simp only [run_bind, pure_bind, loadT_tup, tup_save]
      refine congrArg (Block.run T w body _ · _ _) ?_
      congr 1
      funext a v e
      unfold leave
      cases a.same res' v <;> simp [misuse, tup_save] <;> rfl
  · simp only [loadT_tup]

/-- The same for a loop with an `else`. -/
theorem asked_is_live_out_else (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns []).fn? f = some g → (T f).Good g) {w : WEnv} {res res' : Res}
    {i : Nat} {src : Source} {xs : List Slot} {body rest broken : Block} {γ : Type} {E : Ends V γ} {t : Place} {k : Known} {e : Env} {r : REnv}
    (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loopElseOut res' i src xs body rest broken).typed res t k = true) :
    runFrom ((Block.loopElseOut res' i src xs body rest broken).run T w γ E e r) H =
      runFrom ((Block.loopElseOut res' i src.asked xs body rest broken).run T w γ E e r) H := by
  simp only [Block.typed, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨-, rfl⟩, ⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, hb⟩, -⟩, -⟩ := ht
  simp only [Block.run, loopedElseOut]
  refine over_asked fns hT hk h hs fun hq hp β α _ c ys zs item set K hz hh hc => ?_
  rw [show ((none : Option res'.type), saveT e (false, (0 : Nat)) xs) = (fun n (s : Option res'.type × Tup Bool xs) => (s.1, mapT (fun b => (b, n)) xs s.2)) 0 (none, saveT e false xs) from
    congrArg (Prod.mk _) (mapT_save (fun b => (b, (0 : Nat))) e false xs).symm]
  refine (live_eq_kept_of item hz (fun n s => (s.1, mapT (fun b => (b, n)) xs s.2)) _ _ (fun s => s.1 = none) (fun n s hs => ?_) (fun n s => ?_)
    (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
    (fun L M j s t ⟨hh, hc⟩ _ run => quiet_turn_out fns hT hk hq hp hb _ t M hh hc run) 0 K _ (Nat.zero_le _) ⟨hh, hc⟩ rfl).symm
  · refine bind_congr fun ys => ?_
    simp only [more_map]
    cases ys[n]?.map (item n) with
    | none => simp only [hs]
    | some j =>
      simp only [run_bind, pure_bind, loadT_map, mapT_save]
      refine congrArg (Block.run T w body _ · _ _) ?_
      congr 1
      funext a v e
      unfold leave
      cases a.same res' v <;> simp [misuse, mapT_save] <;> rfl
  · simp only [loadT_map, more_map]
end
end PastaLean.Strict.Blocks
