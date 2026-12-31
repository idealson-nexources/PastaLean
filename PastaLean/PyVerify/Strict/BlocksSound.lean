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
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))]

/-- The reference leads to a list of integers, which is not frozen unless `q`: then nothing is written through it. -/
def There (F : Nat → Prop) (q : Bool) (H : Heap V) (r : Ref (List Int)) : Prop :=
  (∃ xs : List Int, Cell H r xs) ∧ (q = true ∨ ¬F r.addr)

def RowsThere (F : Nat → Prop) (q : Bool) (H : Heap V) (r : Ref (List (Ref (List Int)))) : Prop :=
  Apart V ∧ ∃ rs, Cell H r rs ∧ ∀ c ∈ rs, There F q H c

def Fit (F : Nat → Prop) (q : Bool) (H : Heap V) : Arg → Ty → Prop
  | .int _, .int => True
  | .ints r, .ints => There F q H r
  | .rows r, .rows => RowsThere F q H r
  | .flag _, .bool => True
  | _, _ => False

/-- What was there is still there, and as it was if it is frozen. -/
structure Grows (F : Nat → Prop) (H K : Heap V) : Prop where
  ints : ∀ r, (∃ xs : List Int, Cell H r xs) → ∃ xs : List Int, Cell K r xs
  rows : Apart V → ∀ r (rs : List (Ref (List Int))), Cell H r rs → Cell K r rs
  next : H.next ≤ K.next
  same : ∀ a, F a → K.store a = H.store a

variable {F : Nat → Prop} {q : Bool} {H K L : Heap V} {α β : Type}

theorem Grows.refl (H : Heap V) : Grows F H H := ⟨fun _ h => h, fun _ _ _ h => h, Nat.le_refl _, fun _ _ => rfl⟩
theorem Grows.trans (a : Grows F H K) (b : Grows F K L) : Grows F H L :=
  ⟨fun r h => b.ints r (a.ints r h), fun p r rs h => b.rows p r rs (a.rows p r rs h), Nat.le_trans a.next b.next,
    fun x hx => (b.same x hx).trans (a.same x hx)⟩

theorem There.grows (g : Grows F H K) {r : Ref (List Int)} (h : There F q H r) : There F q K r := ⟨g.ints r h.1, h.2⟩
theorem RowsThere.grows (g : Grows F H K) {r : Ref (List (Ref (List Int)))} (h : RowsThere F q H r) : RowsThere F q K r :=
  let ⟨ap, rs, hr, all⟩ := h
  ⟨ap, rs, g.rows ap r rs hr, fun c hc => (all c hc).grows g⟩
theorem Fit.grows (g : Grows F H K) {a : Arg} {t : Ty} (h : Fit F q H a t) : Fit F q K a t := by
  cases a <;> cases t <;> simp only [Fit] at h ⊢
  · exact There.grows g h
  · exact RowsThere.grows g h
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
  refine ⟨⟨?_, ?_, Nat.le_succ _, fun a ha => ?_⟩, ⟨xs, Storable.inject xs, by simp [Store.update], Storable.project_inject xs⟩,
    .inr fun h => absurd (fr _ h) (Nat.lt_irrefl _)⟩
  · rintro r ⟨ys, v, hv, hp⟩
    exact ⟨ys, v, by simp [Store.update, old hv, hv], hp⟩
  · rintro _ r rs ⟨v, hv, hp⟩
    exact ⟨v, by simp [Store.update, old hv, hv], hp⟩
  · simp [Store.update, Nat.ne_of_lt (fr a ha)]

theorem good_write {r : Ref (List Int)} (h : There F false H r) (ys : List Int) :
    Good F H (fun _ _ => True) (writeRef r ys : HeapM V _) := by
  intro _
  obtain ⟨⟨xs, w, hw, hx⟩, free⟩ := h
  refine ⟨⟨?_, ?_, Nat.le_max_left _ _, fun a ha => ?_⟩, trivial⟩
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

theorem Holds.grows {k : Known} {r : REnv} {w : WEnv} (h : Holds F q H k r w) (g : Grows F H K) : Holds F q K k r w :=
  ⟨fun x hx => (h.refs x hx).grows g, fun x hx => (h.rows x hx).grows g⟩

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
    | .args (.bool :: _), ht => simp [Term.is] at ht
  | ref a rest iha ihr =>
    intro H want h ht hq
    simp only [Term.quiet, Bool.and_eq_true] at hq
    match want, ht with
    | .args (.ints :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (iha H .ref h ht.1 fun x => (hq x).1).bind fun K v g hc =>
        (ihr K (.args ts) (h.grows g) ht.2 fun x => (hq x).2).bind fun L vs g' hv => good_pure (.cons (hc.grows g') hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.rows :: _), ht
    | .args (.bool :: _), ht => simp [Term.is] at ht
  | rows x rest ihr =>
    intro H want h ht hq
    match want, ht with
    | .args (.rows :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (ihr H (.args ts) h ht.2 hq).bind fun L vs g hv => good_pure (.cons ((h.rows x (by simpa using ht.1)).grows g) hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.ints :: _), ht
    | .args (.bool :: _), ht => simp [Term.is] at ht
  | holds a rest iha ihr =>
    intro H want h ht hq
    simp only [Term.quiet, Bool.and_eq_true] at hq
    match want, ht with
    | .args (.bool :: ts), ht =>
      simp only [Term.is, Bool.and_eq_true] at ht
      exact (iha H .bool h ht.1 fun x => (hq x).1).bind fun K v g _ =>
        (ihr K (.args ts) (h.grows g) ht.2 fun x => (hq x).2).bind fun L vs _ hv => good_pure (.cons trivial hv)
    | .ints, ht | .int, ht | .ref, ht | .bool, ht | .args [], ht | .args (.int :: _), ht | .args (.ints :: _), ht
    | .args (.rows :: _), ht => simp [Term.is] at ht

/-- What is done where a path ends is good: in a function that gives `res`, or in a turn. -/
structure Ends.Good {γ : Type} (F : Nat → Prop) (q : Bool) (P : Heap V → γ → Prop) (res : Res) (t : Bool) (E : Ends V γ) : Prop where
  int : t = false → res = .int → ∀ H n, Blocks.Good F H P (E.int n)
  ref : t = false → res = .ref → ∀ H c, There F q H c → Blocks.Good F H P (E.ref c)
  bool : t = false → res = .bool → ∀ H b, Blocks.Good F H P (E.bool b)
  unit : t = false → res = .none → ∀ H, Blocks.Good F H P E.unit
  next : t = true → ∀ H e, Blocks.Good F H P (E.next e)
  stop : t = true → ∀ H e, Blocks.Good F H P (E.stop e)

/-- The ends of a turn give a value, whatever it is. -/
theorem turn_ends {σ : Type} (res : Res) (a b : Env → σ) :
    Ends.Good (V := V) F q (fun _ _ => True) res true { next := fun e => pure (a e), stop := fun e => pure (b e) } :=
  ⟨by simp, by simp, by simp, by simp, fun _ _ _ => good_pure trivial, fun _ _ _ => good_pure trivial⟩

/-- Which names are integers says nothing of what is written. -/
theorem Block.quiet_ints (b : Block) (k : Known) (is : List Nat) : b.quiet { k with ints := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with ints := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem Block.quiet_flags (b : Block) (k : Known) (is : List Nat) : b.quiet { k with flags := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with flags := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem Block.quiet_refs (b : Block) (k : Known) (is : List Nat) : b.quiet { k with refs := is } = b.quiet k := by
  have t (a : Term) : a.quiet { k with refs := is } = a.quiet k := by
    induction a <;> simp_all [Term.quiet, Known.apart, Known.fn?]
  induction b <;> simp_all [Block.quiet, Known.apart, Known.fn?]

theorem block_good (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    (b : Block) : ∀ {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (t : Bool) (k : Known) (H : Heap V) (e : Env) (r : REnv),
      k.fns = fns → Holds F q H k r w → E.Good F q P res t → b.plain = true → b.typed res t k = true →
      (q = true → b.quiet k = true) → Good F H P (b.run T w γ E e r) := by
  have hT' : ∀ k : Known, k.fns = fns → ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro k hk f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  -- A turn of a loop, whatever its state is.
  have turn {i : Nat} {body : Block} (ih : ∀ {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (t : Bool) (k : Known)
      (H : Heap V) (e : Env) (r : REnv), k.fns = fns → Holds F q H k r w → E.Good F q P res t → body.plain = true →
      body.typed res t k = true → (q = true → body.quiet k = true) → Good F H P (body.run T w γ E e r))
      {k : Known} {H : Heap V} {r : REnv} (hk : k.fns = fns) (h : Holds F q H k r w) (hp : body.plain = true)
      (ht : body.typed res true { k with ints := i :: k.ints } = true) (hq : q = true → body.quiet k = true)
      {σ : Type} (a b : Env → σ) (K : Heap V) (e : Env) (g : Grows F H K) :
      Good F K (fun _ _ => True) (body.run T w σ { next := fun e => pure (a e), stop := fun e => pure (b e) } e r) :=
    ih true { k with ints := i :: k.ints } K e r hk ⟨(h.grows g).refs, (h.grows g).rows⟩ (turn_ends res a b) hp ht
      fun x => (Block.quiet_ints body k _).trans (hq x)
  induction b with
  | retInt a =>
    intro γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    exact (term_good (hT' k hk) e r w a H .int h ht.2 hq).bind fun K n _ _ => hE.int ht.1.1 ht.1.2 K n
  | retRef a =>
    intro γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    exact (term_good (hT' k hk) e r w a H .ref h ht.2 hq).bind fun K n _ hc => hE.ref ht.1.1 ht.1.2 K n hc
  | retBool a =>
    intro γ P E t k H e r hk h hE _ ht hq
    simp only [Block.typed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    exact (term_good (hT' k hk) e r w a H .bool h ht.2 hq).bind fun K n _ _ => hE.bool ht.1.1 ht.1.2 K n
  | ret =>
    intro γ P E t k H e r hk h hE _ ht _
    simp only [Block.typed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ht
    exact hE.unit ht.1 ht.2 H
  | raise m => intro γ P E t k H e r _ _ _ _ _ _; exact good_throw ⟨m, .inr (.inl rfl)⟩
  | next => intro γ P E t k H e r _ _ hE _ ht _; exact hE.next (by simpa [Block.typed] using ht) H e
  | stop => intro γ P E t k H e r _ _ hE _ ht _; exact hE.stop (by simpa [Block.typed] using ht) H e
  | set x a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    exact (term_good (hT' k hk) e r w a H .int h ht.1.1.1.1 fun x => (hq x).1).bind fun K v g _ =>
      ih t { k with ints := x :: k.ints } K _ r hk ⟨(h.grows g).refs, (h.grows g).rows⟩ hE hp ht.2
        fun x => (Block.quiet_ints rest k _).trans (hq x).2
  | mark x a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    exact (term_good (hT' k hk) e r w a H .bool h ht.1.1.1.1 fun x => (hq x).1).bind fun K v g _ =>
      ih t { k with flags := x :: k.flags } K _ r hk ⟨(h.grows g).refs, (h.grows g).rows⟩ hE hp ht.2
        fun x => (Block.quiet_flags rest k _).trans (hq x).2
  | bind x a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    refine (term_good (hT' k hk) e r w a H .ref h ht.1.1.1.1 fun x => (hq x).1).bind fun K v g hv =>
      ih t { k with refs := x :: k.refs } K _ _ hk ⟨fun y hy => ?_, (h.grows g).rows⟩ hE hp ht.2
        fun x => (Block.quiet_refs rest k _).trans (hq x).2
    by_cases e : y = x
    · simpa [Lists.REnv.set, e] using hv
    · simpa [Lists.REnv.set, e] using (h.grows g).refs y ((List.mem_cons.mp hy).resolve_left e)
  | push xs a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w xs H .ref h ht.1.1 (by simp)).bind fun K c g hc =>
      (term_good (hT' k hk) e r w a K .int (h.grows g) ht.1.2 (by simp)).bind fun L v g' _ =>
      (good_push (hc.grows g') v).bind fun M _ g'' _ =>
        ih t k M e r hk (((h.grows g).grows g').grows g'') hE hp ht.2 (by simp)
  | remove xs a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w xs H .ref h ht.1.1 (by simp)).bind fun K c g hc =>
      (term_good (hT' k hk) e r w a K .int (h.grows g) ht.1.2 (by simp)).bind fun L v g' _ =>
      (good_takeOut (hc.grows g') v).bind fun M _ g'' _ =>
        ih t k M e r hk (((h.grows g).grows g').grows g'') hE hp ht.2 (by simp)
  | put xs i a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    obtain rfl : q = false := by simpa [Block.quiet] using hq
    refine (term_good (hT' k hk) e r w a H .int h ht.1.1.1 (by simp)).bind fun K v g _ =>
      (term_good (hT' k hk) e r w xs K .ref (h.grows g) ht.1.1.2 (by simp)).bind fun L c g' hc =>
      (term_good (hT' k hk) e r w i L .int ((h.grows g).grows g') ht.1.2 (by simp)).bind fun M j g'' _ =>
      (good_store (hc.grows g'') j v).bind fun N _ g₃ _ =>
        ih t k N e r hk ((((h.grows g).grows g').grows g'').grows g₃) hE hp ht.2 (by simp)
  | change o xs i a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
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
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    obtain ⟨fn, hr, hg, ha⟩ := call_fit (F := F) (H := H) (e := e) (r := r) (w := w) (hT' k hk) ht.1 (fun x => (hq x).1.1)
      fun ts hts => term_good (hT' k hk) e r w as H (.args ts) h hts fun x => (hq x).1.2
    have key := fun K vs => hg F K vs
    rw [hr] at key
    cases g <;> exact ha.bind fun K vs g' hv => (key K vs hv).bind fun L _ g'' _ =>
      ih t k L e r hk ((h.grows g').grows g'') hE hp ht.2 fun x => (hq x).2
  | drop a rest ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    exact (term_good (hT' k hk) e r w a H .int h ht.1 fun x => (hq x).1).bind fun K v g _ =>
      ih t k K e r hk (h.grows g) hE hp ht.2 fun x => (hq x).2
  | ite c a b iha ihb =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    simp only [Block.plain, Bool.and_eq_true] at hp
    refine (term_good (hT' k hk) e r w c H .bool h ht.1.1 fun x => (hq x).1.1).bind fun K v g _ => ?_
    split
    · exact iha t k K e r hk (h.grows g) hE hp.1 ht.1.2 fun x => (hq x).1.2
    · exact ihb t k K e r hk (h.grows g) hE hp.2 ht.2 fun x => (hq x).2
  | loop i src xs body rest ihb ih =>
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    obtain ⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, hb⟩, ht⟩ := ht
    cases src with
    | items a => simp [Block.plain] at hp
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
    intro γ P E t k H e r hk h hE hp ht hq
    simp only [Block.typed, Bool.and_eq_true] at ht
    simp only [Block.quiet, Bool.and_eq_true] at hq
    obtain ⟨⟨⟨⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩, hb⟩, ht⟩, he⟩ := ht
    cases src with
    | items a => simp [Block.plain] at hp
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
theorem fn_good (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns).fn? f = some g → (T f).Good g) (fn : Fn)
    (hp : fn.plain = true) (ht : fn.typed fns = true) : (fn.meaning T).Good fn := by
  intro F H args hargs
  have start : Holds F false H ⟨Lists.slots .int fn.params, Lists.slots .bool fn.params, Lists.slots .ints fn.params, Lists.slots .rows fn.params, fns⟩
      (argRefs args) (argRows args) := by
    constructor <;> intro x hx <;> obtain ⟨a, ha, hf⟩ := slot_fit hargs hx <;> cases a <;> simp only [Fit] at hf
    · simpa [argRefs, ha] using hf
    · simpa [argRows, ha] using hf
  simp only [Fn.typed, hp, ↓reduceIte] at ht
  have go {γ : Type} {P : Heap V → γ → Prop} {E : Ends V γ} (hE : E.Good F false P fn.res false) :=
    block_good fns hT fn.body false _ H (argInts args) (argRefs args) rfl start hE hp ht (by simp)
  cases hr : fn.res <;> rw [hr] at go <;> refine go ⟨?_, ?_, ?_, ?_, by simp, by simp⟩ <;> simp
  · exact fun _ _ => good_unit _
  · exact fun _ _ h => good_pure h
  · exact fun _ => ⟨good_unit _, good_unit _⟩
  · exact fun _ => good_unit _

theorem table_good : ∀ (fns : List Fn), typed fns = true →
    ∀ f g, (Known.mk [] [] [] [] fns).fn? f = some g → (table (V := V) fns f).Good g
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
    (fn.meaning (V := V) fun f => match (Known.mk [] [] [] [] before).fn? f with
      | some g => guard g (table before f) | none => table before f).Good fn := by
  simp only [typed, Bool.and_eq_true] at ht
  refine fn_good before (fun f g hg => ?_) fn hp ht.1
  simp only [hg]
  exact guard_good (table_good before ht.2 f g hg)

theorem misuse_not_allowed : ¬ Allowed (.Raise "TypeError" "argument outside of the declared types") := by
  rintro ⟨m, h | h | h | h⟩ <;> injection h with h <;> exact absurd h (by decide)

/-! ## The items before the first turn, and the items of each turn -/

/-- What comes after a block may as well come at each of its ends. -/
theorem run_bind {w : WEnv} {γ δ : Type} (f : γ → HeapM V δ) (b : Block) : ∀ (E : Ends V γ) (e : Env) (r : REnv),
    b.run T w γ E e r >>= f = b.run T w δ
      { int := fun n => E.int n >>= f, ref := fun c => E.ref c >>= f, bool := fun b => E.bool b >>= f, unit := E.unit >>= f,
        next := fun e => E.next e >>= f, stop := fun e => E.stop e >>= f } e r := by
  induction b with
  | loop i src xs body k _ ih => intro E e r; cases src <;> simp only [Block.run, bind_assoc, ih]
  | loopElse i src xs body k broken _ ih ihe =>
    intro E e r
    cases src <;> simp only [Block.run, bind_assoc, Lists.ite_bind, ih, ihe]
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

attribute [local instance] Calls.instMonadTailHeapM

/-- A loop that asks at each turn for the item, and one over the items of the start: the same when no turn changes
the list. `tup n` adds the number of the turn to the state. -/
theorem live_eq_kept {σ τ : Type} {c : Ref (List Int)} {ys : List Int} {turn : Int → σ → HeapM V (ForInStep σ)}
    {step : Unit → τ → HeapM V (ForInStep τ)} (tup : Nat → σ → τ) (live : τ → HeapM V β) (kept : σ → HeapM V β)
    (hstep : ∀ n s, step () (tup n s) = readRef c >>= fun ys => match ys[n]? with
      | none => pure (.done (tup n s))
      | some j => turn j s >>= fun
        | .yield s => pure (.yield (tup (n + 1) s))
        | .done s => pure (.done (tup (n + 1) s)))
    (rest : ∀ n s, live (tup n s) = kept s)
    (P : Heap V → Prop) (hc : ∀ H, P H → Cell H c ys)
    (same : ∀ (H K : Heap V) j s t, P H → runFrom (turn j s) H = (.ok t, K) → P K) :
    ∀ (n : Nat) (H : Heap V) (s : σ), n ≤ ys.length → P H →
      runFrom (forIn Lean.Loop.mk (tup n s) step >>= live) H = runFrom (forIn (ys.drop n) s turn >>= kept) H := by
  intro n H s hn h
  have unroll (n : Nat) (s : σ) : forIn Lean.Loop.mk (tup n s) step = readRef c >>= fun ys => match ys[n]? with
      | none => pure (tup n s)
      | some j => turn j s >>= fun
        | .yield s => forIn Lean.Loop.mk (tup (n + 1) s) step
        | .done s => pure (tup (n + 1) s) := by
    refine (Lean.Loop.forIn_eq_of_monadTail (m := HeapM V) (l := Lean.Loop.mk) (b := tup n s) (f := step)).trans ?_
    rw [hstep, bind_assoc]
    refine bind_congr fun ys => ?_
    cases ys[n]? with
    | none => simp
    | some j =>
      simp only [bind_assoc]
      refine bind_congr fun t => ?_
      cases t
      · simp
      · simp; rfl
  rw [unroll, bind_assoc, runFrom_bind (read_cell (hc H h))]
  induction k : ys.length - n generalizing n H s with
  | zero =>
    obtain rfl : n = ys.length := by omega
    simp [rest]
  | succ k ih =>
    have lt : n < ys.length := by omega
    rw [List.getElem?_eq_getElem lt, List.drop_eq_getElem_cons lt, List.forIn_cons]
    simp only [bind_assoc]
    rcases e : runFrom (turn ys[n] s) H with ⟨y | t, K⟩
    · rw [runFrom_error e, runFrom_error e]
    · rw [runFrom_bind e, runFrom_bind e]
      cases t with
      | done s => simp [rest]
      | yield s =>
        have hK := same H K _ _ _ h e
        simp only
        rw [unroll, bind_assoc, runFrom_bind (read_cell (hc K hK))]
        exact ih (n + 1) K s (by omega) hK (by omega)

/-- The body of a loop that may be read as one over the items of the start leaves every list as it is. -/
theorem quiet_turn (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {body : Block} {σ : Type} {a b : Env → σ} {k : Known} {r : REnv} (hk : k.fns = fns) (hq : body.quiet k = true)
    (hp : body.plain = true) (ht : body.typed res true { k with ints := i :: k.ints } = true) {c : Ref (List Int)}
    {ys : List Int} (e : Env) (s : σ) (K : Heap V) (h : Holds (fun _ => False) false H k r w) (hc : Cell H c ys)
    (run : runFrom (body.run T w σ { next := fun e => pure (a e), stop := fun e => pure (b e) } e r) H = (.ok s, K)) :
    Holds (fun _ => False) false K k r w ∧ Cell K c ys := by
  have ⟨v, hv, hx⟩ := hc
  have good := block_good (F := (· = c.addr)) (q := true) (P := fun _ _ => True) fns hT body true { k with ints := i :: k.ints } H e r
    hk ⟨fun x hx => ⟨(h.refs x hx).1, .inl rfl⟩, fun x hx => (h.rows x hx).imp id fun ⟨rs, hr, all⟩ =>
      ⟨rs, hr, fun c hc => ⟨(all c hc).1, .inl rfl⟩⟩⟩ (turn_ends res a b) hp ht fun _ => (Block.quiet_ints body k _).trans hq
  have := good fun x hx => by
    rcases Nat.lt_or_ge x H.next with lt | ge
    · exact lt
    · rw [← hx, H.wf x ge] at hv; simp at hv
  rw [run] at this
  exact ⟨h.grows ⟨this.1.ints, this.1.rows, this.1.next, by simp⟩, v, (this.1.same _ rfl).trans hv, hx⟩

/-- The loop over the items of the start does what the loop does that asks for the item at each turn, as Python's: on every
heap where the check holds, whatever aliases there are. -/
theorem kept_is_live (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {a : Term} {xs : List Slot} {body rest : Block} {γ : Type} {E : Ends V γ} {t : Bool} {k : Known} {e : Env} {r : REnv}
    (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loop i (.kept a) xs body rest).typed res t k = true) :
    runFrom ((Block.loop i (.kept a) xs body rest).run T w γ E e r) H =
      runFrom ((Block.loop i (.items a) xs body rest).run T w γ E e r) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht, hq⟩, hp⟩, -⟩, -⟩, -⟩, -⟩, hb⟩, -⟩ := ht
  simp only [Block.run]
  have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
  rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
  · rw [runFrom_error run, runFrom_error run]
  · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
    rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc), ← tup_save]
    refine (live_eq_kept (fun n s => tup n xs s) _ _ (fun n s => ?_) (fun n s => ?_)
      (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
      (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 K _ (Nat.zero_le _) ⟨h.grows g, hc⟩).symm
    · refine bind_congr fun ys => ?_
      rw [more_tup]
      cases ys[n]? with
      | none => rfl
      | some j => simp only [run_bind, pure_bind, loadT_tup, tup_save]; rfl
    · rw [loadT_tup]

/-- The same for a loop with an `else`. -/
theorem kept_is_live_else (fns : List Fn) (hT : ∀ f g, (Known.mk [] [] [] [] fns).fn? f = some g → (T f).Good g) {w : WEnv} {res : Res}
    {i : Nat} {a : Term} {xs : List Slot} {body rest broken : Block} {γ : Type} {E : Ends V γ} {t : Bool} {k : Known} {e : Env} {r : REnv}
    (hk : k.fns = fns) (h : Holds (fun _ => False) false H k r w)
    (ht : (Block.loopElse i (.kept a) xs body rest broken).typed res t k = true) :
    runFrom ((Block.loopElse i (.kept a) xs body rest broken).run T w γ E e r) H =
      runFrom ((Block.loopElse i (.items a) xs body rest broken).run T w γ E e r) H := by
  have hT' : ∀ f g, k.fn? f = some g → (T f).Good g := by
    intro f g hg; refine hT f g ?_; simpa [Known.fn?, hk] using hg
  simp only [Block.typed, Source.typed, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hq⟩, hp⟩, -⟩, -⟩, -⟩, -⟩, hb⟩, -⟩, -⟩ := ht
  simp only [Block.run]
  have good := term_good hT' e r w a H .ref h ht (by simp) (by simp)
  rcases run : runFrom (a.runRef T e r w) H with ⟨x | c, K⟩ <;> rw [run] at good
  · rw [runFrom_error run, runFrom_error run]
  · obtain ⟨g, ⟨ys, hc⟩, -⟩ := good
    rw [runFrom_bind run, runFrom_bind run, runFrom_bind (read_cell hc), runFrom_bind (read_cell hc),
      ← mapT_save (fun b => (b, (0 : Nat)))]
    refine (live_eq_kept (fun n s => mapT (fun b => (b, n)) xs s) _ _ (fun n s => ?_) (fun n s => ?_)
      (fun K => Holds (fun _ => False) false K k r w ∧ Cell K c ys) (fun _ h => h.2)
      (fun L M j s t ⟨hh, hc⟩ run => quiet_turn fns hT hk hq hp hb _ t M hh hc run) 0 K _ (Nat.zero_le _) ⟨h.grows g, hc⟩).symm
    · refine bind_congr fun ys => ?_
      simp only [more_map]
      cases ys[n]? with
      | none => rfl
      | some j => simp only [run_bind, pure_bind, loadT_map, mapT_save]; rfl
    · simp only [loadT_map, more_map]
end
end PastaLean.Strict.Blocks
