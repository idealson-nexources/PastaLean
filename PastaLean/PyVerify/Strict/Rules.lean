import PastaLean.PyAPI

/-!
# Strict translation — the rules

A first-order fragment (exact integers, lists of integers, lists of such lists), its meaning on the heap
and on plain values, the certificate that must come with a function, and what an accepted certificate
gives. Variables are positions, so a renamed function is the same `Fn`.

`Task.lean` reads an `Fn` from the IR, and proves for the emitted definition `f` that
`f x₀ … = Fn.run fn [x₀, …]` (or `Fn.value`). The meaning of the IR in Python is outside of this file.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PastaLean.Strict
open PastaLean

inductive Ty | int | ints | rows | bool | flags
  deriving Repr, DecidableEq, Inhabited

/-- A list of integers: a parameter, or the element `k` of a parameter that is a list of lists. -/
inductive Place | param (x : Nat) | edge (x k : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Op | add | sub | mul
  deriving Repr, DecidableEq, Inhabited

inductive Expr
  | lit (n : Int) | var (x : Nat) | neg (a : Expr) | bin (o : Op) (a b : Expr)
  | len (p : Place) | rowCount (x : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Append where
  place : Place
  item : Expr
  deriving Repr, DecidableEq, Inhabited

inductive Exit | ret (e : Expr) | none | raise (msg : String)
  deriving Repr, DecidableEq, Inhabited

structure Fn where
  params : List Ty
  body : List Append
  exit : Exit
  deriving Repr, DecidableEq, Inhabited

/-! ## Meaning on the heap -/

inductive Arg | int (n : Int) | ints (r : Ref (List Int)) | rows (r : Ref (List (Ref (List Int)))) | flag (b : Bool)
  | flags (r : Ref (List Bool))
  deriving Inhabited

/-- A truth value among the integers of a program. -/
def ofFlag (b : Bool) : Int := if b then 1 else 0

def Op.eval : Op → Int → Int → Int
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b

section
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))]

/-- An argument of another type than the declared one: excluded by `Fn.typed` and `Shows`. -/
def misuse {α : Type} : HeapM V α := throw (.Raise "TypeError" "argument outside of the declared types")

def Place.ref (args : List Arg) : Place → HeapM V (Ref (List Int))
  | .param x => match args[x]? with | some (.ints r) => pure r | _ => misuse
  | .edge x k => match args[x]? with | some (.rows r) => listRefAt r k | _ => misuse

def Expr.run (args : List Arg) : Expr → HeapM V Int
  | .lit n => pure n
  | .var x => match args[x]? with | some (.int n) => pure n | _ => misuse
  | .neg a => do return -(← a.run args)
  | .bin o a b => do
    let m ← a.run args
    let n ← b.run args
    return o.eval m n
  | .len p => do
    let r ← p.ref args
    let xs ← readRef r
    return (xs.length : Int)
  | .rowCount x => match args[x]? with
    | some (.rows r) => do
      let xs ← readRef r
      return (xs.length : Int)
    | _ => misuse

def Append.run (args : List Arg) (s : Append) : HeapM V Unit := do
  let r ← s.place.ref args
  let v ← s.item.run args
  modifyRef r (· ++ [v])

def runBody (args : List Arg) : List Append → HeapM V Unit
  | [] => pure ()
  | s :: rest => do s.run args; runBody args rest

abbrev Exit.Out : Exit → Type | .ret _ => Int | _ => Unit

def Exit.run (args : List Arg) : (e : Exit) → HeapM V e.Out
  | .ret e => e.run args
  | .none => pure ()
  | .raise msg => throw (.Raise "ValueError" msg)

def Fn.run (fn : Fn) (args : List Arg) : HeapM V fn.exit.Out := do
  runBody args fn.body
  fn.exit.run args
end

/-! ## Meaning on plain values, for functions without effect -/

inductive Plain | int (n : Int) | ints (xs : List Int) | rows (xss : List (List Int))
  deriving Inhabited

def Place.items (args : List Plain) : Place → List Int
  | .param x => match args[x]? with | some (.ints xs) => xs | _ => []
  | .edge x k => match args[x]? with | some (.rows xss) => xss[k]?.getD [] | _ => []

def Expr.value (args : List Plain) : Expr → Int
  | .lit n => n
  | .var x => match args[x]? with | some (.int n) => n | _ => 0
  | .neg a => -(a.value args)
  | .bin o a b => o.eval (a.value args) (b.value args)
  | .len p => (p.items args).length
  | .rowCount x => match args[x]? with | some (.rows xss) => xss.length | _ => 0

def Fn.value (fn : Fn) (args : List Plain) : Int :=
  match fn.exit with | .ret e => e.value args | _ => 0

/-! ## What a function needs and does, and its certificate -/

/-- What the caller must establish. The number is the position of the parameter. -/
inductive Fact
  | exactInt (x : Nat) | intList (x : Nat) | rowList (x : Nat)
  /-- The list has at least `n` elements. -/
  | edges (x n : Nat)
  | builtinLen | builtinValueError | builtinRange | appendSucceeds
  /-- Making a list succeeds, and nobody looks at the memory in use, the collector or a stack frame. -/
  | newUnobserved
  deriving Repr, DecidableEq, Inhabited

inductive Mode | value | heap
  deriving Repr, DecidableEq, Inhabited

structure Certificate where
  mode : Mode
  facts : List Fact
  reads : List Place
  writes : List Place
  deriving Repr, DecidableEq, Inhabited

/-- The places whose length is read, in order; `rowCount` reads the cell of the parameter itself. -/
def Expr.reads : Expr → List Place
  | .lit _ | .var _ => []
  | .neg a => a.reads
  | .bin _ a b => a.reads ++ b.reads
  | .len p => [p]
  | .rowCount x => [.param x]

def Exit.reads : Exit → List Place | .ret e => e.reads | _ => []

def Fn.reads (fn : Fn) : List Place := fn.body.flatMap (·.item.reads) ++ fn.exit.reads
def Fn.writes (fn : Fn) : List Place := fn.body.map (·.place)

/-- How many elements of the parameter `x` the places reach. -/
def reach (x : Nat) : List Place → Nat
  | [] => 0
  | .edge y k :: rest => if y = x then max (k + 1) (reach x rest) else reach x rest
  | _ :: rest => reach x rest

def typeFacts (places : List Place) : Nat → List Ty → List Fact
  | _, [] => []
  | x, .int :: rest => .exactInt x :: typeFacts places (x + 1) rest
  | x, .bool :: rest | x, .flags :: rest => typeFacts places (x + 1) rest
  | x, .ints :: rest => .intList x :: typeFacts places (x + 1) rest
  | x, .rows :: rest =>
    (if reach x places = 0 then [.rowList x] else [.rowList x, .edges x (reach x places)])
      ++ typeFacts places (x + 1) rest

def Fn.needs (fn : Fn) : List Fact :=
  typeFacts (fn.reads ++ fn.writes) 0 fn.params
    ++ (if fn.reads = [] then [] else [.builtinLen])
    ++ (match fn.exit with | .raise _ => [.builtinValueError] | _ => [])
    ++ (if fn.writes = [] then [] else [.appendSucceeds])

def Place.typed (ps : List Ty) : Place → Bool
  | .param x => ps[x]? == some .ints
  | .edge x _ => ps[x]? == some .rows

def Expr.typed (ps : List Ty) : Expr → Bool
  | .lit _ => true
  | .var x => ps[x]? == some .int
  | .neg a => a.typed ps
  | .bin _ a b => a.typed ps && b.typed ps
  | .len p => p.typed ps
  | .rowCount x => ps[x]? == some .rows

def Fn.typed (fn : Fn) : Bool :=
  fn.body.all (fun s => s.place.typed fn.params && s.item.typed fn.params)
    && match fn.exit with | .ret e => e.typed fn.params | _ => true

/-- No write and no exception: the caller can only see the returned integer. -/
def Fn.pure (fn : Fn) : Bool := fn.body.isEmpty && match fn.exit with | .ret _ => true | _ => false

/-- Facts, reads and writes must be exactly those of the function: one too many is an invented
hypothesis or a wrong effect, and one missing is an obligation hidden from the caller. -/
def check (fn : Fn) (c : Certificate) : Bool :=
  fn.typed && c.facts == fn.needs && c.reads == fn.reads && c.writes == fn.writes
    && (c.mode == .heap || fn.pure)

/-! ## What an accepted certificate gives -/

theorem check_spec {fn : Fn} {c : Certificate} (h : check fn c = true) :
    fn.typed = true ∧ c.facts = fn.needs ∧ c.reads = fn.reads ∧ c.writes = fn.writes ∧
      (c.mode = .value → fn.pure = true) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ht, hf⟩, hr⟩, hw⟩, hm⟩ := h
  refine ⟨ht, hf, hr, hw, fun hv => hm.resolve_left ?_⟩
  simp [hv]

/-- A write is never accepted in value mode, whatever the certificate says. -/
theorem no_write_in_value {fn : Fn} {c : Certificate} (h : check fn c = true) (hv : c.mode = .value) :
    fn.body = [] ∧ ∃ e, fn.exit = .ret e := by
  have hp := (check_spec h).2.2.2.2 hv
  rcases fn with ⟨ps, _ | ⟨s, rest⟩, _ | _ | _⟩ <;> simp_all [Fn.pure]

section
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))]

/-- The cell of `r` holds `a`. -/
def Cell {α : Type} [Storable V α] (H : Heap V) (r : Ref α) (a : α) : Prop :=
  ∃ v, H.store r.addr = some v ∧ Storable.project v = some a

/-- The argument `a` on the heap `H` is what a caller would write as `p`. Nothing is said of aliases. -/
inductive Shows (H : Heap V) : Arg → Plain → Prop
  | int (n : Int) : Shows H (.int n) (.int n)
  | ints {r : Ref (List Int)} {xs : List Int} (h : Cell H r xs) : Shows H (.ints r) (.ints xs)
  | rows {r : Ref (List (Ref (List Int)))} {rs : List (Ref (List Int))} {xss : List (List Int)}
      (h : Cell H r rs) (all : List.Forall₂ (Cell H) rs xss) : Shows H (.rows r) (.rows xss)

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem runFrom_bind {α β : Type} {m : HeapM V α} {H K : Heap V} {a : α}
    (h : runFrom m H = (.ok a, K)) (f : α → HeapM V β) : runFrom (m >>= f) H = runFrom (f a) K := by
  change (match EStateM.bind m f H with | .ok a h => (Except.ok a, h) | .error e h => (.error e, h)) = _
  change (match m H with | .ok a h => (Except.ok a, h) | .error e h => (.error e, h)) = _ at h
  unfold EStateM.bind
  split at h <;> simp_all
  rfl

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem runFrom_pure {α : Type} (a : α) (H : Heap V) : runFrom (Pure.pure a : HeapM V α) H = (.ok a, H) := rfl

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem read_cell {α : Type} [Storable V α] {H : Heap V} {r : Ref α} {a : α} (h : Cell H r a) :
    runFrom (readRef r) H = (.ok a, H) := by
  obtain ⟨v, hv, ha⟩ := h
  simp [runFrom, readRef, HeapM.run, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, hv, ha, pure, EStateM.pure]

theorem shows_get {H : Heap V} {args : List Arg} {vals : List Plain}
    (s : List.Forall₂ (Shows H) args vals) {x : Nat} {p : Plain} (h : vals[x]? = some p) :
    ∃ a, args[x]? = some a ∧ Shows H a p := by
  induction s generalizing x with
  | nil => simp at h
  | cons hd _ ih =>
    cases x with
    | zero => obtain rfl : _ = p := by simpa using h
              exact ⟨_, rfl, hd⟩
    | succ x => simpa using ih (by simpa using h)

theorem cell_get {H : Heap V} {rs : List (Ref (List Int))} {xss : List (List Int)}
    (s : List.Forall₂ (Cell H) rs xss) {k : Nat} (h : k < xss.length) :
    ∃ r, rs[k]? = some r ∧ Cell H r (xss[k]?.getD []) := by
  induction s generalizing k with
  | nil => simp at h
  | cons hd _ ih =>
    cases k with
    | zero => exact ⟨_, rfl, by simpa using hd⟩
    | succ k => simpa using ih (by simpa using h)

/-- The values have the declared types, and the lists of lists the elements that are used. -/
def Plain.fits : Plain → Ty → Prop
  | .int _, .int | .ints _, .ints | .rows _, .rows => True
  | _, _ => False

def Fits (ps : List Ty) (vals : List Plain) (places : List Place) : Prop :=
  List.Forall₂ Plain.fits vals ps ∧
  ∀ x k, Place.edge x k ∈ places → ∀ xss, vals[x]? = some (.rows xss) → k < xss.length

theorem fits_get {ps : List Ty} {vals : List Plain} (h : List.Forall₂ Plain.fits vals ps) {x : Nat} {t : Ty}
    (hx : ps[x]? = some t) : ∃ p, vals[x]? = some p ∧ p.fits t := by
  induction h generalizing x with
  | nil => simp at hx
  | cons hd _ ih =>
    cases x with
    | zero => obtain rfl : _ = t := by simpa using hx
              exact ⟨_, rfl, hd⟩
    | succ x => simpa using ih (by simpa using hx)

theorem place_run {H : Heap V} {args : List Arg} {vals : List Plain} {ps : List Ty}
    (s : List.Forall₂ (Shows H) args vals) (p : Place) (ht : p.typed ps = true)
    (hf : Fits ps vals [p]) :
    ∃ r, runFrom (p.ref args) H = (.ok r, H) ∧ Cell H r (p.items vals) := by
  cases p with
  | param x =>
    obtain ⟨p, hp, ok⟩ := fits_get hf.1 (by simpa [Place.typed] using ht)
    obtain ⟨a, ha, sh⟩ := shows_get s hp
    cases sh <;> simp [Plain.fits] at ok
    case ints r xs c => exact ⟨r, by simp [Place.ref, ha, runFrom_pure], by simpa [Place.items, hp] using c⟩
  | edge x k =>
    obtain ⟨p, hp, ok⟩ := fits_get hf.1 (by simpa [Place.typed] using ht)
    obtain ⟨a, ha, sh⟩ := shows_get s hp
    cases sh <;> simp [Plain.fits] at ok
    case rows r rs xss c all =>
      obtain ⟨q, hq, cq⟩ := cell_get all (hf.2 x k (by simp) xss hp)
      refine ⟨q, ?_, by simpa [Place.items, hp] using cq⟩
      simp only [Place.ref, ha, listRefAt]
      rw [runFrom_bind (read_cell c)]
      simp only [Int.toNat_natCast, hq, show ¬ ((k : Int) < 0) by omega, ↓reduceIte]
      rfl

theorem expr_run {H : Heap V} {args : List Arg} {vals : List Plain} {ps : List Ty}
    (s : List.Forall₂ (Shows H) args vals) (e : Expr) (ht : e.typed ps = true)
    (hf : Fits ps vals e.reads) : runFrom (e.run args) H = (.ok (e.value vals), H) := by
  induction e with
  | lit n => rfl
  | var x =>
    obtain ⟨p, hp, ok⟩ := fits_get hf.1 (by simpa [Expr.typed] using ht)
    obtain ⟨a, ha, sh⟩ := shows_get s hp
    cases sh <;> simp [Plain.fits] at ok
    simp [Expr.run, Expr.value, ha, hp, runFrom_pure]
  | neg a ih =>
    simp only [Expr.run]
    rw [runFrom_bind (ih ht hf)]; rfl
  | bin o a b iha ihb =>
    simp only [Expr.typed, Bool.and_eq_true] at ht
    have fa : Fits ps vals a.reads := ⟨hf.1, fun x k h => hf.2 x k (by simp [Expr.reads, h])⟩
    have fb : Fits ps vals b.reads := ⟨hf.1, fun x k h => hf.2 x k (by simp [Expr.reads, h])⟩
    simp only [Expr.run]
    rw [runFrom_bind (iha ht.1 fa), runFrom_bind (ihb ht.2 fb)]; rfl
  | len p =>
    obtain ⟨r, hr, c⟩ := place_run s p ht hf
    simp only [Expr.run]
    rw [runFrom_bind hr, runFrom_bind (read_cell c)]; rfl
  | rowCount x =>
    obtain ⟨p, hp, ok⟩ := fits_get hf.1 (by simpa [Expr.typed] using ht)
    obtain ⟨a, ha, sh⟩ := shows_get s hp
    cases sh <;> simp [Plain.fits] at ok
    case rows r rs xss c all =>
      simp only [Expr.run, ha]
      rw [runFrom_bind (read_cell c)]
      simp [Expr.value, hp, runFrom_pure, all.length_eq]

/-- Value mode is right: with the declared types and lengths, and whatever the aliases, the function on
the heap returns what the function on the contents returns, and leaves the heap as it was. -/
theorem value_sound {fn : Fn} {c : Certificate} (h : check fn c = true) (hv : c.mode = .value)
    {H : Heap V} {args : List Arg} {vals : List Plain} (s : List.Forall₂ (Shows H) args vals)
    (hf : Fits fn.params vals c.reads) :
    ∃ e : Expr, ∃ he : fn.exit = .ret e,
      runFrom (fn.run args) H = (.ok (he ▸ fn.value vals), H) := by
  obtain ⟨hb, e, he⟩ := no_write_in_value h hv
  obtain ⟨ht, -, hr, -, -⟩ := check_spec h
  rcases fn with ⟨ps, body, exit⟩
  subst hb he
  refine ⟨e, rfl, ?_⟩
  rw [hr] at hf
  exact expr_run s e (by simpa [Fn.typed] using ht) (by simpa [Fn.reads, Exit.reads] using hf)

/-! ### Effects: only the declared places are written -/

/-- The heap is the same after `m`, however it ends. -/
def Keeps {α : Type} (m : HeapM V α) : Prop := ∀ H, (runFrom m H).2 = H

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem runFrom_error {α β : Type} {m : HeapM V α} {H K : Heap V} {x : PyException}
    (h : runFrom m H = (.error x, K)) (f : α → HeapM V β) : runFrom (m >>= f) H = (.error x, K) := by
  change (match EStateM.bind m f H with | .ok a h => (Except.ok a, h) | .error e h => (.error e, h)) = _
  change (match m H with | .ok a h => (Except.ok a, h) | .error e h => (.error e, h)) = _ at h
  unfold EStateM.bind
  split at h <;> simp_all

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem Keeps.bind {α β : Type} {m : HeapM V α} {f : α → HeapM V β} (hm : Keeps m) (hf : ∀ a, Keeps (f a)) :
    Keeps (m >>= f) := by
  intro H
  have h := hm H
  rcases e : runFrom m H with ⟨_ | a, K⟩ <;> rw [e] at h <;> subst h
  · rw [runFrom_error e]
  · rw [runFrom_bind e]; exact hf a K

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem keeps_pure {α : Type} (a : α) : Keeps (pure a : HeapM V α) := fun _ => rfl
omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem keeps_throw {α : Type} (x : PyException) : Keeps (throw x : HeapM V α) := fun _ => rfl

omit [Storable V (List Int)] [Storable V (List (Ref (List Int)))] in
theorem keeps_read {α : Type} [Storable V α] (r : Ref α) : Keeps (readRef r : HeapM V α) := by
  intro H
  simp only [runFrom, readRef, HeapM.run, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get]
  cases H.store r.addr with
  | none => rfl
  | some v => cases h : Storable.project (α := α) v <;> simp only [h] <;> rfl

theorem keeps_place (args : List Arg) (p : Place) : Keeps (p.ref args : HeapM V _) := by
  cases p with
  | param x => simp only [Place.ref]; split <;> first | exact keeps_pure _ | exact keeps_throw _
  | edge x k =>
    simp only [Place.ref]; split
    · refine (keeps_read _).bind fun xs => ?_
      simp only [show ¬ ((k : Int) < 0) by omega, ↓reduceIte]
      cases xs[(k : Int).toNat]? with
      | none => exact keeps_throw _
      | some r => exact keeps_pure r
    · exact keeps_throw _

theorem keeps_expr (args : List Arg) (e : Expr) : Keeps (e.run args : HeapM V _) := by
  induction e with
  | lit n => exact keeps_pure _
  | var x => simp only [Expr.run]; split <;> first | exact keeps_pure _ | exact keeps_throw _
  | neg a ih => exact ih.bind fun _ => keeps_pure _
  | bin o a b iha ihb => exact iha.bind fun _ => ihb.bind fun _ => keeps_pure _
  | len p => exact (keeps_place args p).bind fun _ => (keeps_read _).bind fun _ => keeps_pure _
  | rowCount x =>
    simp only [Expr.run]; split
    · exact (keeps_read _).bind fun _ => keeps_pure _
    · exact keeps_throw _

/-- `q` is an address that the place `p` names, in some state of the heap. -/
def Names (V : Type) [Storable V (List Int)] [Storable V (List (Ref (List Int)))]
    (args : List Arg) (p : Place) (q : Nat) : Prop :=
  ∃ (H : Heap V) (r : Ref (List Int)), runFrom (p.ref args) H = (.ok r, H) ∧ r.addr = q

/-- An append changes only the cell that its place names where it starts, whether it succeeds or not. -/
theorem append_frame (args : List Arg) (s : Append) (H : Heap V) {q : Nat}
    (h : (runFrom (s.run args) H).2.store q ≠ H.store q) :
    ∃ r, runFrom (s.place.ref args) H = (.ok r, H) ∧ r.addr = q := by
  have hp := keeps_place args s.place H
  rcases ep : runFrom (s.place.ref args) H with ⟨x | r, K⟩ <;> rw [ep] at hp <;> subst hp
  · simp only [Append.run] at h
    rw [runFrom_error ep] at h; exact absurd rfl h
  · refine ⟨r, rfl, ?_⟩
    simp only [Append.run] at h
    rw [runFrom_bind ep] at h
    have he := keeps_expr args s.item K
    rcases ee : runFrom (s.item.run args) K with ⟨x | v, L⟩ <;> rw [ee] at he <;> subst he
    · rw [runFrom_error ee] at h; exact absurd rfl h
    · rw [runFrom_bind ee] at h
      simp only [modifyRef] at h
      have hr := keeps_read (V := V) r L
      rcases er : runFrom (readRef r) L with ⟨x | xs, M⟩ <;> rw [er] at hr <;> subst hr
      · rw [runFrom_error er] at h; exact absurd rfl h
      · rw [runFrom_bind er] at h
        by_contra ne
        exact h (by simp [runFrom, writeRef, HeapM.run, EStateM.run, modify, modifyGet, MonadStateOf.modifyGet,
          EStateM.modifyGet, Store.update, Ne.symm ne])

theorem body_frame (args : List Arg) (body : List Append) (H : Heap V) {q : Nat}
    (h : (runFrom (runBody args body) H).2.store q ≠ H.store q) :
    ∃ s ∈ body, Names V args s.place q := by
  induction body generalizing H with
  | nil => exact absurd rfl h
  | cons s rest ih =>
    simp only [runBody] at h
    by_cases hs : (runFrom (s.run args) H).2.store q = H.store q
    · rcases e : runFrom (s.run args) H with ⟨x | _, K⟩ <;> rw [e] at hs
      · rw [runFrom_error e] at h; exact absurd hs h
      · rw [runFrom_bind e] at h
        obtain ⟨t, ht, n⟩ := ih K (fun eq => h (eq.trans hs))
        exact ⟨t, List.mem_cons_of_mem _ ht, n⟩
    · obtain ⟨r, hr, hq⟩ := append_frame args s H hs
      exact ⟨s, List.mem_cons_self, H, r, hr, hq⟩

/-- Effects are complete: every cell that the function changes, even one that raises, is named by a
write of the certificate. -/
theorem writes_sound {fn : Fn} {c : Certificate} (h : check fn c = true) (args : List Arg) (H : Heap V)
    {q : Nat} (hq : (runFrom (fn.run args) H).2.store q ≠ H.store q) :
    ∃ p ∈ c.writes, Names V args p q := by
  have key : (runFrom (fn.run args) H).2.store q = (runFrom (runBody args fn.body) H).2.store q := by
    have hx : Keeps (fn.exit.run args : HeapM V _) := by
      cases fn.exit with
      | ret e => exact keeps_expr args e
      | none => exact keeps_pure _
      | raise msg => exact keeps_throw _
    simp only [Fn.run]
    rcases e : runFrom (runBody args fn.body) H with ⟨x | _, K⟩
    · rw [runFrom_error e]
    · rw [runFrom_bind e, hx K]
  rw [key] at hq
  obtain ⟨s, hs, n⟩ := body_frame args fn.body H hq
  rw [(check_spec h).2.2.2.1]
  exact ⟨s.place, List.mem_map_of_mem hs, n⟩
end

/-! ## The emitted definition

The goal is `f x₀ … = Fn.run fn [.int x₀, …]` or `Fn.value fn [.ints x₀, …]`, with a closed `fn`. -/

/-- For a program without lists of lists, whose universe has no place for them: `Fn.run` asks for the
instance and, with no parameter of type `rows`, never uses it. -/
@[reducible] def rowsAsInts {V : Type} [Storable V (List Int)] : Storable V (List (Ref (List Int))) where
  inject rs := Storable.inject (rs.map fun r => (r.addr : Int))
  project v := (Storable.project v : Option (List Int)).map (·.map fun n => ⟨n.toNat⟩)
  project_inject rs := by simp [Storable.project_inject, Function.comp_def]

/-- The same for a program without lists of truth values: a list of `1` and `0`. -/
@[reducible] def flagsAsInts {V : Type} [Storable V (List Int)] : Storable V (List Bool) where
  inject bs := Storable.inject (bs.map fun b => if b then (1 : Int) else 0)
  project v := (Storable.project v : Option (List Int)).map (·.map (· != 0))
  project_inject bs := by
    simp only [Storable.project_inject, Option.map_some, List.map_map, Option.some.injEq]
    exact (List.map_congr_left fun b _ => by cases b <;> rfl).trans (List.map_id bs)

theorem readRefM_eq {V α : Type} [Storable V α] (r : Ref α) : (readRefM r : HeapM V α) = readRef r := rfl
theorem modifyRefM_eq {V α : Type} [Storable V α] (r : Ref α) (f : α → α) :
    (modifyRefM r f : HeapM V Unit) = modifyRef r f := rfl
theorem listRefAtM_eq {V α : Type} [Storable V (List (Ref α))] (r : Ref (List (Ref α))) (i : Int) :
    (listRefAtM r i : HeapM V (Ref α)) = listRefAt r i := rfl
theorem pyLen_list {α : Type} (xs : List α) : pyLen xs = (xs.length : Int) := rfl
theorem pyAdd_int (a b : Int) : a +ₚ b = a + b := rfl
theorem pySub_int (a b : Int) : a -ₚ b = a - b := rfl
theorem pyMul_int (a b : Int) : a *ₚ b = a * b := rfl
theorem pyAppend_eq {α : Type} (xs : List α) (a : α) : pyAppend xs a = xs ++ [a] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih
theorem pyGetItem_nat {α : Type} [Inhabited α] (xss : List (List α)) (k : Nat) :
    xss[k]?.getD [] = pyGetItem xss (k : Int) := by
  have out (s : String) : (pyPanic s : List α) = [] := rfl
  change _ = pyListGetItem xss (k : Int)
  simp only [pyListGetItem, out, show ¬ ((k : Int) < 0) by omega, ↓reduceIte, decide_false, Bool.false_or,
    Int.toNat_natCast, decide_eq_true_eq, beq_iff_eq]
  by_cases h : k < xss.length
  · simp [h, show ¬ xss.length = 0 by omega, show ¬ ((k : Int) ≥ xss.length) by omega]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt h), show (k : Int) ≥ xss.length by omega]

/-- Closes the goals that `Task.lean` states. The definition `f` must have been unfolded. -/
macro "strict_same" : tactic => `(tactic| first
  | rfl
  | (simp only [Fn.run, Fn.value, runBody, Append.run, Exit.run, Expr.run, Expr.value, Place.ref, Place.items,
      Op.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, readRefM_eq, modifyRefM_eq, listRefAtM_eq,
      pyLen_list, pyAppend_eq, pyAdd_int, pySub_int, pyMul_int, pyGetItem_nat,
      Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, bind_assoc, pure_bind, bind_pure, bind_pure_unit]
     first | done | rfl))

end PastaLean.Strict
