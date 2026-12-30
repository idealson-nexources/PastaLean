import PastaLean.PyVerify.Strict.Lists

/-!
# Strict translation — lists held in a dict with text keys

`Prog.run` is the meaning on the heap: a dict is a cell with its pairs in Python's order, and its values are
references to lists, so that `d["a"]`, a parameter and a local may name the same list. `Task.lean` proves for
the emitted definition `f x₀ … = Prog.run fn [x₀, …]`: the same value or the same exception, and the same
heap, hence the same order of the keys. `writes_sound` says which cells of the caller may change.

The keys are exact texts (a fact of the certificate): `1`, `True` and objects with their own `__eq__` or
`__hash__` are outside.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PastaLean.Strict.Shelves

abbrev Shelf := PyOrdDict String (Ref (List Int))

inductive Ty | int | text | ints | shelf
  deriving Repr, DecidableEq, Inhabited

inductive Key | lit (s : String) | var (x : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What names a list: a variable, or a key of a dict. -/
inductive At | slot (x : Nat) | entry (d : Nat) (k : Key)
  deriving Repr, DecidableEq, Inhabited

inductive Term
  | lit (n : Int) | var (x : Nat) | neg (a : Term) | bin (o : Op) (a b : Term)
  | len (p : At) | item (p : At) (k : Term) | count (d : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Test
  | rel (r : Rel) (a b : Term) | same (p q : At) | has (k : Key) (d : Nat) | not (t : Test)
  deriving Repr, DecidableEq, Inhabited

inductive Res | none | int | bool | pair
  deriving Repr, DecidableEq, Inhabited

inductive Exit | int (e : Term) | bool (t : Test) | pair (e : Term) (t : Test)
  deriving Repr, DecidableEq, Inhabited

/-- `take` gives a list one more name, `store` one more key; neither copies it. -/
inductive Block
  | done
  | ret (e : Exit)
  | set (x : Nat) (e : Term) (next : Block)
  | take (x : Nat) (p : At) (next : Block)
  | new (x : Nat) (items : List Term) (next : Block)
  | push (p : At) (e : Term) (next : Block)
  | store (d : Nat) (k : Key) (p : At) (next : Block)
  | drop (d : Nat) (k : Key) (next : Block)
  | ite (c : Test) (yes no next : Block)
  deriving Repr, DecidableEq, Inhabited

structure Prog where
  params : List Ty
  body : Block
  res : Res
  deriving Repr, DecidableEq, Inhabited

/-! ## Meaning on the heap -/

inductive Arg | int (n : Int) | text (s : String) | ints (r : Ref (List Int)) | shelf (r : Ref Shelf)
  deriving Inhabited

abbrev Slots := Nat → Option Arg

def Slots.set (s : Slots) (x : Nat) (v : Arg) : Slots := fun y => if y = x then some v else s y

@[reducible] def Res.Out : Res → Type | .none => Unit | .int => Int | .bool => Bool | .pair => Int × Bool

/-- A variable that is not bound, or holds another type: no accepted function comes to it, since its
emitted definition would have to raise this error. -/
def misuse : PyException := .Raise "TypeError" "variable outside of the declared types"

def keyError (k : String) : PyException := .Raise "KeyError" (pyReprify k)

def Key.get (s : Slots) : Key → Except PyException String
  | .lit t => .ok t
  | .var x => match s x with | some (.text t) => .ok t | _ => .error misuse

section
variable {V : Type} [Storable V (List Int)] [Storable V Shelf]

def Key.run (s : Slots) : Key → HeapM V String
  | .lit t => pure t
  | .var x => match s x with | some (.text t) => pure t | _ => throw misuse

def shelfRef (s : Slots) (d : Nat) : HeapM V (Ref Shelf) :=
  match s d with | some (.shelf r) => pure r | _ => throw misuse

/-- `d[k]`: the reference, not the content. -/
def shelfGet (r : Ref Shelf) (k : String) : HeapM V (Ref (List Int)) := do
  let c ← readRef r
  match c.get? k with | some v => pure v | none => throw (keyError k)

def shelfDrop (r : Ref Shelf) (k : String) : HeapM V Unit := do
  let c ← readRef r
  if c.has k then writeRef r (c.erase k) else throw (keyError k)

def At.run (s : Slots) : At → HeapM V (Ref (List Int))
  | .slot x => match s x with | some (.ints r) => pure r | _ => throw misuse
  | .entry d k => do
    let r ← shelfRef s d
    let k ← k.run s
    shelfGet r k

def Term.run (s : Slots) : Term → HeapM V Int
  | .lit n => pure n
  | .var x => match s x with | some (.int n) => pure n | _ => throw misuse
  | .neg a => do return -(← a.run s)
  | .bin o a b => do
    let m ← a.run s
    let n ← b.run s
    return o.eval m n
  | .len p => do
    let r ← p.run s
    let c ← readRef r
    return (c.length : Int)
  | .item p k => do
    let r ← p.run s
    let k ← k.run s
    let c ← readRef r
    if Lists.Inside c k then return Lists.nth c k else throw (Lists.indexErrorAt k)
  | .count d => do
    let r ← shelfRef s d
    let c ← readRef r
    return (c.items.length : Int)

def runs (s : Slots) : List Term → HeapM V (List Int)
  | [] => pure []
  | a :: rest => do
    let v ← a.run s
    let vs ← runs s rest
    return v :: vs

/-- `is` compares the references (`same_iff`). -/
def Test.run (s : Slots) : Test → HeapM V Bool
  | .rel r a b => do
    let m ← a.run s
    let n ← b.run s
    return decide (r.holds m n)
  | .same p q => do
    let a ← p.run s
    let b ← q.run s
    return a.same b
  | .has k d => do
    let k ← k.run s
    let r ← shelfRef s d
    let c ← readRef r
    return c.has k
  | .not t => do return !(← t.run s)

def Exit.run (s : Slots) : (r : Res) → Exit → HeapM V r.Out
  | .int, .int e => e.run s
  | .bool, .bool t => t.run s
  | .pair, .pair e t => do
    let n ← e.run s
    let b ← t.run s
    return (n, b)
  | _, _ => throw misuse

def Block.run (res : Res) : Block → Slots → (Slots → HeapM V res.Out) → HeapM V res.Out
  | .done, s, next => next s
  | .ret e, s, _ => e.run s res
  | .set x e rest, s, next => do
    let v ← e.run s
    rest.run res (s.set x (.int v)) next
  | .take x p rest, s, next => do
    let r ← p.run s
    rest.run res (s.set x (.ints r)) next
  | .new x as rest, s, next => do
    let vs ← runs s as
    let r ← alloc vs
    rest.run res (s.set x (.ints r)) next
  | .push p e rest, s, next => do
    let r ← p.run s
    let v ← e.run s
    modifyRef r (· ++ [v])
    rest.run res s next
  | .store d k p rest, s, next => do
    let v ← p.run s
    let r ← shelfRef s d
    let k ← k.run s
    modifyRef r (·.insert k v)
    rest.run res s next
  | .drop d k rest, s, next => do
    let r ← shelfRef s d
    let k ← k.run s
    shelfDrop r k
    rest.run res s next
  | .ite c yes no rest, s, next => do
    let b ← c.run s
    if b then yes.run res s fun s => rest.run res s next
    else no.run res s fun s => rest.run res s next

/-- The end without `return`: Python's `None`, which only a function without a result may give. -/
def Prog.last (res : Res) : HeapM V res.Out :=
  match res with | .none => pure () | .int | .bool | .pair => throw misuse

def Prog.run (fn : Prog) (args : List Arg) : HeapM V fn.res.Out :=
  fn.body.run fn.res (fun x => args[x]?) fun _ => Prog.last fn.res
end

/-! ## What the certificate says -/

/-- Does every path return? `none`: a text after a `return` on every path, or a `return` on some paths only
that the shape of the emitted program does not follow. -/
def Block.returns : Block → Option Bool
  | .done => some false
  | .ret _ => some true
  | .set _ _ rest | .take _ _ rest | .new _ _ rest | .push _ _ rest | .store _ _ _ rest | .drop _ _ rest =>
    rest.returns
  | .ite _ a b rest => do
    let a ← a.returns
    let b ← b.returns
    if a && b then if rest = .done then some true else none else rest.returns

def Block.exits : Block → List Exit
  | .done => []
  | .ret e => [e]
  | .set _ _ rest | .take _ _ rest | .new _ _ rest | .push _ _ rest | .store _ _ _ rest | .drop _ _ rest =>
    rest.exits
  | .ite _ a b rest => a.exits ++ b.exits ++ rest.exits

def Exit.fits : Res → Exit → Bool
  | .int, .int _ | .bool, .bool _ | .pair, .pair .. => true
  | _, _ => false

/-- Every path ends as the type says. -/
def Prog.closed (fn : Prog) : Bool :=
  fn.body.exits.all (·.fits fn.res) && fn.body.returns == some (fn.res != .none)

/-- The lists that get one more name or key. -/
def Block.moved : Block → List At
  | .done | .ret _ => []
  | .take _ p rest | .store _ _ p rest => p :: rest.moved
  | .set _ _ rest | .new _ _ rest | .push _ _ rest | .drop _ _ rest => rest.moved
  | .ite _ a b rest => a.moved ++ b.moved ++ rest.moved

def Block.pushed : Block → List At
  | .done | .ret _ => []
  | .push p _ rest => p :: rest.pushed
  | .set _ _ rest | .take _ _ rest | .new _ _ rest | .store _ _ _ rest | .drop _ _ rest => rest.pushed
  | .ite _ a b rest => a.pushed ++ b.pushed ++ rest.pushed

/-- The dicts whose keys or values change. -/
def Block.rekeyed : Block → List Nat
  | .done | .ret _ => []
  | .store d _ _ rest | .drop d _ rest => d :: rest.rekeyed
  | .set _ _ rest | .take _ _ rest | .new _ _ rest | .push _ _ rest => rest.rekeyed
  | .ite _ a b rest => a.rekeyed ++ b.rekeyed ++ rest.rekeyed

def At.ofCaller (n : Nat) : At → Bool | .slot x => x < n | .entry .. => true

/-- The places whose list, as they name it when the function starts, may be appended to. Once a list has
moved, an `append` may reach it by its other name: then the moved places count too. -/
def Prog.lists (fn : Prog) : List At :=
  if fn.body.pushed = [] then []
  else (fn.body.pushed ++ fn.body.moved).eraseDups.filter (·.ofCaller fn.params.length)

def Prog.dicts (fn : Prog) : List Nat := fn.body.rekeyed.eraseDups

/-! ## Effects: only the declared cells of the caller change -/

theorem same_iff (a b : Ref (List Int)) : a.same b = true ↔ a.addr = b.addr := beq_iff_eq

theorem get?_erase {d : Shelf} {k a : String} {r : Ref (List Int)} (h : (d.erase k).get? a = some r) :
    d.get? a = some r := by
  by_cases e : a = k
  · subst e
    have : (d.erase a).has a = false := by
      rw [Bool.eq_false_iff, ne_eq, PyOrdDict.has_iff, PyOrdDict.keys_erase]; simp
    rw [PyOrdDict.has, h] at this; cases this
  · rwa [PyOrdDict.get?_erase_other d e] at h

section
variable {V : Type} [Storable V (List Int)] [Storable V Shelf]

/-- A cell holds a list or a dict, not both. True of the emitted `Val`, one constructor for each type. -/
def Apart (V : Type) [Storable V (List Int)] [Storable V Shelf] : Prop :=
  ∀ xs : List Int, (Storable.project (Storable.inject xs : V) : Option Shelf) = none

/-- The dict at the address `a`. -/
def shelfAt (H : Heap V) (a : Nat) : Option Shelf := (H.store a).bind Storable.project

/-- `q` is the list that `p` names when the function starts. -/
def Named (H : Heap V) (s₀ : Slots) (p : At) (q : Nat) : Prop :=
  match p with
  | .slot x => ∃ r, s₀ x = some (.ints r) ∧ r.addr = q
  | .entry d k => ∃ r c t v, s₀ d = some (.shelf r) ∧ shelfAt H r.addr = some c ∧ k.get s₀ = .ok t ∧
      c.get? t = some v ∧ v.addr = q

/-- A list that has moved, or that the function made. -/
def Loose (H : Heap V) (s₀ : Slots) (m : List At) (q : Nat) : Prop := H.next ≤ q ∨ ∃ p ∈ m, Named H s₀ p q

/-- `K` comes after `H`: which cells may differ, and where the lists that a key or a variable names are from. -/
structure Follows (H : Heap V) (s₀ : Slots) (m w : List At) (ds : List Nat) (s : Slots) (K : Heap V) : Prop where
  next : H.next ≤ K.next
  cells : ∀ q < H.next, K.store q ≠ H.store q →
    (∃ p ∈ w ++ m, Named H s₀ p q) ∧ w ≠ [] ∨ ∃ d ∈ ds, ∃ r, s₀ d = some (.shelf r) ∧ r.addr = q
  shelves : ∀ a c, shelfAt K a = some c → ∀ t v, c.get? t = some v →
    (∃ c₀, shelfAt H a = some c₀ ∧ c₀.get? t = some v) ∨ Loose H s₀ m v.addr
  slots : ∀ x v, s x = some v → s₀ x = some v ∨ (∃ n, v = .int n) ∨ ∃ r, v = .ints r ∧ Loose H s₀ m r.addr

variable {H K : Heap V} {s₀ s : Slots} {m w : List At} {ds : List Nat}

theorem Follows.key (h : Follows H s₀ m w ds s K) {k : Key} {t : String} (e : k.get s = .ok t) : k.get s₀ = .ok t := by
  cases k with
  | lit => exact e
  | var x =>
    simp only [Key.get] at e ⊢
    split at e <;> cases e
    next hs => rcases h.slots x _ hs with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> [rw [h]; cases h; cases h]

theorem Follows.shelf (h : Follows H s₀ m w ds s K) {d : Nat} {r : Ref Shelf} (e : s d = some (.shelf r)) :
    s₀ d = some (.shelf r) := by
  rcases h.slots d _ e with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> [exact h; cases h; cases h]

/-! What the steps give. -/

theorem read_cases {α : Type} [Storable V α] (r : Ref α) (K : Heap V) :
    (∃ c, runFrom (readRef r) K = (.ok c, K) ∧ (K.store r.addr).bind Storable.project = some c) ∨
      ∃ x, runFrom (readRef r) K = (.error x, K) := by
  have hk := keeps_read r K
  rcases e : runFrom (readRef r) K with ⟨x | c, L⟩ <;> rw [e] at hk <;> subst hk
  · exact .inr ⟨x, rfl⟩
  · refine .inl ⟨c, rfl, ?_⟩
    simp only [runFrom, readRef, HeapM.run, EStateM.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get] at e
    cases h : L.store r.addr with
    | none => simp only [h] at e; cases e
    | some v => cases hp : Storable.project (α := α) v <;> simp only [h, hp] at e <;> cases e; simpa using hp

theorem keeps_key (s : Slots) (k : Key) : Keeps (k.run s : HeapM V _) := by
  cases k with
  | lit => exact keeps_pure _
  | var x => simp only [Key.run]; split <;> first | exact keeps_pure _ | exact keeps_throw _

theorem keeps_shelfRef (s : Slots) (d : Nat) : Keeps (shelfRef s d : HeapM V _) := by
  simp only [shelfRef]; split <;> first | exact keeps_pure _ | exact keeps_throw _

theorem keeps_shelfGet (r : Ref Shelf) (k : String) : Keeps (shelfGet r k : HeapM V _) :=
  (keeps_read _).bind fun _ => by split <;> first | exact keeps_pure _ | exact keeps_throw _

theorem keeps_at (s : Slots) (p : At) : Keeps (p.run s : HeapM V _) := by
  cases p with
  | slot x => simp only [At.run]; split <;> first | exact keeps_pure _ | exact keeps_throw _
  | entry d k => exact (keeps_shelfRef s d).bind fun _ => (keeps_key s k).bind fun _ => keeps_shelfGet _ _

theorem keeps_term (s : Slots) (e : Term) : Keeps (e.run s : HeapM V _) := by
  induction e with
  | lit => exact keeps_pure _
  | var x => simp only [Term.run]; split <;> first | exact keeps_pure _ | exact keeps_throw _
  | neg a ih => exact ih.bind fun _ => keeps_pure _
  | bin o a b iha ihb => exact iha.bind fun _ => ihb.bind fun _ => keeps_pure _
  | len p => exact (keeps_at s p).bind fun _ => (keeps_read _).bind fun _ => keeps_pure _
  | item p k ih =>
    refine (keeps_at s p).bind fun _ => ih.bind fun _ => (keeps_read _).bind fun _ => ?_
    split <;> first | exact keeps_pure _ | exact keeps_throw _
  | count d => exact (keeps_shelfRef s d).bind fun _ => (keeps_read _).bind fun _ => keeps_pure _

theorem keeps_terms (s : Slots) (as : List Term) : Keeps (runs s as : HeapM V _) := by
  induction as with
  | nil => exact keeps_pure _
  | cons a rest ih => exact (keeps_term s a).bind fun _ => ih.bind fun _ => keeps_pure _

theorem keeps_test (s : Slots) (t : Test) : Keeps (t.run s : HeapM V _) := by
  induction t with
  | rel r a b => exact (keeps_term s a).bind fun _ => (keeps_term s b).bind fun _ => keeps_pure _
  | same p q => exact (keeps_at s p).bind fun _ => (keeps_at s q).bind fun _ => keeps_pure _
  | has k d =>
    exact (keeps_key s k).bind fun _ => (keeps_shelfRef s d).bind fun _ => (keeps_read _).bind fun _ => keeps_pure _
  | not t ih => exact ih.bind fun _ => keeps_pure _

theorem keeps_exit (s : Slots) (r : Res) (e : Exit) : Keeps (e.run s r : HeapM V _) := by
  cases r <;> cases e <;> first
    | exact keeps_throw _
    | exact keeps_term s _
    | exact keeps_test s _
    | exact (keeps_term s _).bind fun _ => (keeps_test s _).bind fun _ => keeps_pure _

/-- A step that keeps the heap, with what is known of its result, then the others. -/
theorem after {α β : Type} {P : Except PyException β × Heap V → Prop} {a : HeapM V α} (ha : Keeps a)
    {f : α → HeapM V β} (stop : ∀ x, P (.error x, K)) (go : ∀ v, runFrom a K = (.ok v, K) → P (runFrom (f v) K)) :
    P (runFrom (a >>= f) K) := by
  have h := ha K
  rcases e : runFrom a K with ⟨x | v, L⟩ <;> rw [e] at h <;> subst h
  · rw [runFrom_error e]; exact stop x
  · rw [runFrom_bind e]; exact go v e

theorem key_run {k : Key} {t : String} (h : runFrom (k.run s) K = (.ok t, K)) : k.get s = .ok t := by
  cases k with
  | lit => cases h; rfl
  | var x => simp only [Key.run, Key.get] at h ⊢; split at h <;> cases h; rfl

theorem shelfRef_run {d : Nat} {r : Ref Shelf} (h : runFrom (shelfRef s d) K = (.ok r, K)) :
    s d = some (.shelf r) := by
  simp only [shelfRef] at h; split at h <;> cases h; assumption

/-- A missing key is a `KeyError` with the `repr` of the key, and nothing has changed. -/
theorem shelfGet_missing {r : Ref Shelf} {c : Shelf} (h : Cell K r c) {k : String} (hk : c.get? k = none) :
    runFrom (shelfGet r k) K = (.error (keyError k), K) := by
  simp only [shelfGet]; rw [runFrom_bind (read_cell h), hk]; rfl

theorem shelfGet_run {r : Ref Shelf} {k : String} {v : Ref (List Int)}
    (h : runFrom (shelfGet r k) K = (.ok v, K)) : ∃ c, shelfAt K r.addr = some c ∧ c.get? k = some v := by
  simp only [shelfGet] at h
  rcases read_cases r K with ⟨c, hc, hs⟩ | ⟨x, hx⟩
  · rw [runFrom_bind hc] at h
    refine ⟨c, hs, ?_⟩
    split at h <;> cases h; assumption
  · rw [runFrom_error hx] at h; cases h

/-- The list that a place names now is the one it named at the start, or a loose one. -/
theorem Follows.named (h : Follows H s₀ m w ds s K) {p : At} {r : Ref (List Int)}
    (e : runFrom (p.run s) K = (.ok r, K)) : Named H s₀ p r.addr ∨ Loose H s₀ m r.addr := by
  cases p with
  | slot x =>
    simp only [At.run] at e
    split at e <;> cases e
    next hs =>
    rcases h.slots x _ hs with h | ⟨_, h⟩ | ⟨_, h, l⟩ <;> [exact .inl ⟨r, h, rfl⟩; cases h; (cases h; exact .inr l)]
  | entry d k =>
    revert e
    refine after (P := fun o => o = (.ok r, K) → _) (keeps_shelfRef s d) (fun _ h => by cases h) fun a ha => ?_
    refine after (P := fun o => o = (.ok r, K) → _) (keeps_key s k) (fun _ h => by cases h) fun t ht e => ?_
    obtain ⟨c, hc, hv⟩ := shelfGet_run e
    rcases h.shelves _ c hc t r hv with ⟨c₀, h₀, hv⟩ | l
    · exact .inl ⟨a, c₀, t, r, h.shelf (shelfRef_run ha), h₀, h.key (key_run ht), hv, rfl⟩
    · exact .inr l

theorem Follows.loose (h : Follows H s₀ m w ds s K) {p : At} (hp : p ∈ m) {r : Ref (List Int)}
    (e : runFrom (p.run s) K = (.ok r, K)) : Loose H s₀ m r.addr :=
  (h.named e).elim (fun n => .inr ⟨p, hp, n⟩) id

theorem Follows.set (h : Follows H s₀ m w ds s K) (x : Nat) {v : Arg}
    (hv : (∃ n, v = .int n) ∨ ∃ r, v = .ints r ∧ Loose H s₀ m r.addr) : Follows H s₀ m w ds (s.set x v) K := by
  refine ⟨h.next, h.cells, h.shelves, fun y u hu => ?_⟩
  by_cases e : y = x
  · simp only [Slots.set, e, ↓reduceIte, Option.some.injEq] at hu; exact .inr (hu ▸ hv)
  · simp only [Slots.set, e, ↓reduceIte] at hu; exact h.slots y u hu

/-- The heap after `writeRef`. -/
def put {α : Type} [Storable V α] (K : Heap V) (r : Ref α) (a : α) : Heap V := (runFrom (writeRef r a) K).2

theorem put_store {α : Type} [Storable V α] (r : Ref α) (a : α) (q : Nat) :
    (put K r a).store q = if q = r.addr then some (Storable.inject a) else K.store q := rfl

theorem Follows.write_list (apart : Apart V) (h : Follows H s₀ m w ds s K) {r : Ref (List Int)} (xs : List Int)
    (hr : H.next ≤ r.addr ∨ (∃ p ∈ w ++ m, Named H s₀ p r.addr) ∧ w ≠ []) : Follows H s₀ m w ds s (put K r xs) := by
  refine ⟨h.next.trans (Nat.le_max_left _ _), fun q hq ne => ?_, fun a c hc => ?_, h.slots⟩
  · rw [put_store] at ne
    split at ne
    · next e => exact .inl (hr.resolve_left (by omega) |> (e ▸ ·))
    · exact h.cells q hq ne
  · rw [shelfAt, put_store] at hc
    split at hc
    · simp [apart xs] at hc
    · exact h.shelves a c hc

theorem Follows.write_shelf (h : Follows H s₀ m w ds s K) {d : Nat} (hd : d ∈ ds) {r : Ref Shelf}
    (hr : s d = some (.shelf r)) (c : Shelf) (hc : ∀ t v, c.get? t = some v →
      (∃ c', shelfAt K r.addr = some c' ∧ c'.get? t = some v) ∨ Loose H s₀ m v.addr) :
    Follows H s₀ m w ds s (put K r c) := by
  refine ⟨h.next.trans (Nat.le_max_left _ _), fun q hq ne => ?_, fun a c₁ h₁ t v hv => ?_, h.slots⟩
  · rw [put_store] at ne
    split at ne
    · next e => exact .inr ⟨d, hd, r, h.shelf hr, e.symm⟩
    · exact h.cells q hq ne
  · rw [shelfAt, put_store] at h₁
    split at h₁
    · next e =>
      subst e
      simp only [Option.bind_some, Storable.project_inject, Option.some.injEq] at h₁
      subst h₁
      rcases hc t v hv with ⟨c', hc', hv⟩ | l
      · exact h.shelves _ c' hc' t v hv
      · exact .inr l
    · exact h.shelves a c₁ h₁ t v hv

theorem Follows.alloc (apart : Apart V) (h : Follows H s₀ m w ds s K) (xs : List Int) :
    Follows H s₀ m w ds s (runFrom (alloc xs) K).2 := by
  have st (q : Nat) : (runFrom (PastaLean.alloc xs) K).2.store q =
      if q = K.next then some (Storable.inject xs) else K.store q := rfl
  refine ⟨h.next.trans (Nat.le_succ _), fun q hq ne => ?_, fun a c hc => ?_, h.slots⟩
  · rw [st, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hq h.next))] at ne; exact h.cells q hq ne
  · rw [shelfAt, st] at hc
    split at hc
    · simp [apart xs] at hc
    · exact h.shelves a c hc

/-- However a block ends, only the declared cells differ. -/
theorem run_follows (apart : Apart V) {res : Res} {P : Except PyException res.Out × Heap V → Prop}
    (hP : ∀ o s K, Follows H s₀ m w ds s K → P (o, K)) (b : Block) {next : Slots → HeapM V res.Out}
    (h : Follows H s₀ m w ds s K) (hm : b.moved ⊆ m) (hw : b.pushed ⊆ w) (hd : b.rekeyed ⊆ ds)
    (hn : ∀ s K, Follows H s₀ m w ds s K → P (runFrom (next s) K)) : P (runFrom (b.run res s next) K) := by
  induction b generalizing K s next with
  | done => exact hn s K h
  | ret e =>
    have k := keeps_exit s res e K
    rcases r : runFrom (e.run s res) K with ⟨o, L⟩
    rw [r] at k; subst k
    simp only [Block.run]; rw [r]; exact hP o s L h
  | set x e rest ih =>
    exact after (keeps_term s e) (fun _ => hP _ s K h) fun v _ => ih (h.set x (.inl ⟨v, rfl⟩)) hm hw hd hn
  | take x p rest ih =>
    simp only [Block.moved, List.cons_subset] at hm
    exact after (keeps_at s p) (fun _ => hP _ s K h) fun r hr => ih (h.set x (.inr ⟨r, rfl, h.loose hm.1 hr⟩)) hm.2 hw hd hn
  | new x as rest ih =>
    refine after (keeps_terms s as) (fun _ => hP _ s K h) fun vs _ => ?_
    rw [runFrom_bind (show runFrom (alloc vs) K = (.ok ⟨K.next⟩, (runFrom (alloc vs) K).2) from rfl)]
    exact ih ((h.alloc apart vs).set x (.inr ⟨_, rfl, .inl h.next⟩)) hm hw hd hn
  | push p e rest ih =>
    simp only [Block.pushed, List.cons_subset] at hw
    refine after (keeps_at s p) (fun _ => hP _ s K h) fun r hr => after (keeps_term s e) (fun _ => hP _ s K h) fun v _ => ?_
    simp only [modifyRef, bind_assoc]
    refine after (keeps_read r) (fun _ => hP _ s K h) fun c _ => ?_
    rw [runFrom_bind (show runFrom (writeRef r (c ++ [v])) K = (.ok (), put K r (c ++ [v])) from rfl)]
    refine ih (h.write_list apart _ ?_) hm hw.2 hd hn
    have ne : w ≠ [] := List.ne_nil_of_mem hw.1
    rcases h.named hr with n | l | ⟨q, hq, n⟩
    · exact .inr ⟨⟨p, List.mem_append_left _ hw.1, n⟩, ne⟩
    · exact .inl l
    · exact .inr ⟨⟨q, List.mem_append_right _ hq, n⟩, ne⟩
  | store d k p rest ih =>
    simp only [Block.moved, List.cons_subset] at hm
    simp only [Block.rekeyed, List.cons_subset] at hd
    refine after (keeps_at s p) (fun _ => hP _ s K h) fun v hv => after (keeps_shelfRef s d) (fun _ => hP _ s K h) fun r hr =>
      after (keeps_key s k) (fun _ => hP _ s K h) fun t _ => ?_
    simp only [modifyRef, bind_assoc]
    rcases read_cases r K with ⟨c, hc, hs⟩ | ⟨x, hx⟩
    · rw [runFrom_bind hc, runFrom_bind (show runFrom (writeRef r (c.insert t v)) K =
        (.ok (), put K r (c.insert t v)) from rfl)]
      refine ih (h.write_shelf hd.1 (shelfRef_run hr) _ fun a u hu => ?_) hm.2 hw hd.2 hn
      rw [PyOrdDict.get?_insert] at hu
      split at hu
      · cases hu; exact .inr (h.loose hm.1 hv)
      · exact .inl ⟨c, hs, hu⟩
    · rw [runFrom_error hx]; exact hP _ s K h
  | drop d k rest ih =>
    simp only [Block.rekeyed, List.cons_subset] at hd
    refine after (keeps_shelfRef s d) (fun _ => hP _ s K h) fun r hr => after (keeps_key s k) (fun _ => hP _ s K h) fun t _ => ?_
    simp only [shelfDrop, bind_assoc]
    rcases read_cases r K with ⟨c, hc, hs⟩ | ⟨x, hx⟩
    · rw [runFrom_bind hc]
      by_cases hk : c.has t = true
      · rw [ite_eq_left hk, runFrom_bind (show runFrom (writeRef r (c.erase t)) K =
          (.ok (), put K r (c.erase t)) from rfl)]
        exact ih (h.write_shelf hd.1 (shelfRef_run hr) _ fun a u hu => .inl ⟨c, hs, get?_erase hu⟩) hm hw hd.2 hn
      · rw [ite_eq_right hk, runFrom_error (show runFrom (throw (keyError t)) K = (.error _, K) from rfl)]
        exact hP _ s K h
    · rw [runFrom_error hx]; exact hP _ s K h
  | ite c yes no rest iy ino ir =>
    simp only [Block.moved, Block.pushed, Block.rekeyed, List.append_subset] at hm hw hd
    refine after (keeps_test s c) (fun _ => hP _ s K h) fun b _ => ?_
    split
    · exact iy h hm.1.1 hw.1.1 hd.1.1 fun s K h => ir h hm.2 hw.2 hd.2 hn
    · exact ino h hm.1.2 hw.1.2 hd.1.2 fun s K h => ir h hm.2 hw.2 hd.2 hn

/-- Effects are complete, whatever the aliases and however the function ends: a cell of the caller that has
changed is a list that a place of `fn.lists` named when the function started, or a dict of `fn.dicts`. -/
theorem writes_sound (apart : Apart V) (fn : Prog) (args : List Arg) (hl : args.length = fn.params.length)
    (H : Heap V) {q : Nat} (hq : q < H.next)
    (ne : (runFrom (fn.run args) H).2.store q ≠ H.store q) :
    (∃ p ∈ fn.lists, Named H (fun x => args[x]?) p q) ∨ ∃ d ∈ fn.dicts, ∃ r, args[d]? = some (.shelf r) ∧ r.addr = q := by
  have start : Follows H (fun x => args[x]?) fn.body.moved fn.body.pushed fn.body.rekeyed (fun x => args[x]?) H :=
    ⟨Nat.le_refl _, fun _ _ h => absurd rfl h, fun a c hc t v hv => .inl ⟨c, hc, hv⟩, fun _ _ h => .inl h⟩
  have last (K : Heap V) : (runFrom (Prog.last fn.res : HeapM V _) K).2 = K := by
    generalize fn.res = r; cases r <;> rfl
  obtain ⟨s, h⟩ := run_follows apart (P := fun o => ∃ s, Follows H (fun x => args[x]?) fn.body.moved
    fn.body.pushed fn.body.rekeyed s o.2) (fun o s K h => ⟨s, h⟩) fn.body (next := fun _ => Prog.last fn.res) start
    (fun _ h => h) (fun _ h => h) (fun _ h => h) fun s K h => ⟨s, by rw [last K]; exact h⟩
  rcases h.cells q hq ne with ⟨⟨p, hp, n⟩, hw⟩ | ⟨d, hd, h⟩
  · by_cases hx : p.ofCaller fn.params.length = true
    · exact .inl ⟨p, by simp only [Prog.lists, hw, ↓reduceIte, List.mem_filter, List.mem_eraseDups]; exact ⟨hp, hx⟩, n⟩
    · cases p with
      | entry => simp [At.ofCaller] at hx
      | slot x =>
        obtain ⟨r, hr, -⟩ := n
        simp only [At.ofCaller, decide_eq_true_eq, Nat.not_lt] at hx
        change args[x]? = _ at hr
        rw [List.getElem?_eq_none (hl ▸ hx)] at hr; cases hr
  · exact .inr ⟨d, by simpa [Prog.dicts] using hd, h⟩
end

/-! ## The emitted definition -/

section
variable {V : Type} [Storable V (List Int)] [Storable V Shelf]

theorem getItemM_shelf (r : Ref Shelf) (k : String) : (getItemM r k : HeapM V (Ref (List Int))) = shelfGet r k := by
  change getItemRef r k = _
  simp only [getItemRef, readItemRef, shelfGet, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun c => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyKeyError?, PyOrdDict.has, pyGetItem, PyGetItem.getItem]
  obtain ⟨o, h⟩ : ∃ o, c.get? k = o := ⟨_, rfl⟩
  cases o with
  | none => simp only [h]; rfl
  | some v => simp only [h, Option.isSome_some, Bool.true_or, ↓reduceIte, pure_bind]

theorem setItemM_shelf (r : Ref Shelf) (k : String) (v : Ref (List Int)) :
    (setItemM r k v : HeapM V Unit) = modifyRef r (·.insert k v) := by
  change setItemRef r k v = _
  simp only [setItemRef, readItemRef, modifyRef, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun c => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyKeyError?, decide_true, Bool.or_true, ↓reduceIte, pure_bind]
  rfl

theorem delItemM_shelf (r : Ref Shelf) (k : String) : (delItemM r k : HeapM V Unit) = shelfDrop r k := by
  change delItemRef r k = _
  simp only [delItemRef, readItemRef, shelfDrop, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun c => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyKeyError?]
  cases c.has k <;> rfl
end

theorem pyLen_shelf (c : Shelf) : pyLen c = (c.items.length : Int) := rfl
theorem pyContains_shelf (c : Shelf) (k : String) : pyContains c k = c.has k := rfl

/-- `decide_eq_true_eq` for any instance: the one of `Rel.holds` is not the one that is found for `<`. -/
theorem decide_iff {p : Prop} {i : Decidable p} : (@decide p i = true) = p := by simp

-- not `rfl`: `simp` would rewrite below the `Decidable` instance of an `if` and leave it ill-typed
theorem is_same (a b : Ref (List Int)) : pyIs a b = a.same b := (rfl)
theorem beq_int (a b : Int) : (a == b) = decide (a = b) := rfl

/-- One normal form for the emitted `do` and for `Prog.run`. -/
macro "shelf_simp" : tactic => `(tactic| simp only [Prog.run, Prog.last, Block.run, Exit.run, Test.run, Term.run, runs,
  At.run, Key.run, shelfRef, Slots.set, Rel.holds, Op.eval, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
  OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, ↓reduceIte, List.getElem?_cons_zero,
  List.getElem?_cons_succ, id, readRefM_eq, modifyRefM_eq, Lists.allocM_eq, Lists.getItemM_eq, getItemM_shelf,
  setItemM_shelf, delItemM_shelf, pyLen_shelf, pyContains_shelf, Lists.throw_bind, pyLen_list, pyAppend_eq, dite_eq_ite,
  beq_iff_eq, bne, ne_eq, beq_int, is_same, decide_iff, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false,
  Bool.not_not, decide_eq_false_iff_not, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int, bind_assoc, pure_bind,
  bind_pure, bind_pure_unit, Lists.ite_bind, *])

end PastaLean.Strict.Shelves
