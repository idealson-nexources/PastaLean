import PastaLean.PyVerify.Strict.Flow
import PastaLean.PyVerify.Twin
import Init.Internal.Order.While

/-!
# Strict translation — lists with branches, integer locals and loops

One syntax, two meanings. `Prog.value` computes on the contents; a list that the function makes is a value
there. `Prog.run` works on the heap: a list is a cell, `append` changes it for every name.
`value_sound` says when the first may stand for the second: nothing that the caller can see is appended to,
and the lists made here have one name, which the syntax gives them.

An index outside of the list is an `IndexError` in both meanings. `Task.lean` proves for the emitted
definition `f`, whose type has no exceptions, `Prog.value fn [x₀, …] = .ok (f x₀ …)`: no index of an accepted
function is outside, whatever the arguments. In heap mode it proves `f x₀ … = Prog.run fn [x₀, …]`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PastaLean.Strict.Lists

inductive Term
  | lit (n : Int) | var (x : Nat) | neg (a : Term) | bin (o : Op) (a b : Term)
  | len (xs : Nat) | item (xs : Nat) (k : Term)
  deriving Repr, DecidableEq, Inhabited

structure Test where
  rel : Rel
  left : Term
  right : Term
  deriving Repr, DecidableEq, Inhabited

/-- What a loop goes through; read once, before the first turn. -/
inductive Source | range (n : Term) | items (xs : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `new` is a literal of integers, `push` is `append`. -/
inductive Block
  | done
  | ret (e : Term)
  | set (x : Nat) (e : Term) (next : Block)
  | new (xs : Nat) (items : List Term) (next : Block)
  | push (xs : Nat) (e : Term) (next : Block)
  | ite (c : Test) (yes no next : Block)
  | loop (i : Nat) (src : Source) (body next : Block)
  | while (c : Test) (body next : Block)
  deriving Repr, DecidableEq, Inhabited

/-- `unit`: the function returns `None`, at its end. -/
structure Prog where
  params : List Ty
  body : Block
  unit : Bool
  deriving Repr, DecidableEq, Inhabited

/-! ## Meaning on the contents -/

abbrev LEnv := Nat → List Int

def LEnv.set (l : LEnv) (x : Nat) (v : List Int) : LEnv := fun y => if y = x then v else l y

def Inside (xs : List Int) (k : Int) : Prop := -(xs.length : Int) ≤ k ∧ k < xs.length

instance (xs : List Int) (k : Int) : Decidable (Inside xs k) := inferInstanceAs (Decidable (_ ∧ _))

/-- The item `k`, from the end if `k` is negative. The `0` outside is never read (`Term.safe`). -/
def nth (xs : List Int) (k : Int) : Int :=
  if Inside xs k then (xs[(if k < 0 then k + xs.length else k).toNat]?).getD 0 else 0

def Term.eval (e : Env) (l : LEnv) : Term → Int
  | .lit n => n
  | .var x => e x
  | .neg a => -(a.eval e l)
  | .bin o a b => o.eval (a.eval e l) (b.eval e l)
  | .len xs => ((l xs).length : Int)
  | .item xs k => nth (l xs) (k.eval e l)

/-- No `IndexError`. -/
def Term.safe (e : Env) (l : LEnv) : Term → Prop
  | .lit _ | .var _ | .len _ => True
  | .neg a => a.safe e l
  | .bin _ a b => a.safe e l ∧ b.safe e l
  | .item xs k => k.safe e l ∧ Inside (l xs) (k.eval e l)

instance Term.decSafe (e : Env) (l : LEnv) : (a : Term) → Decidable (a.safe e l)
  | .lit _ | .var _ | .len _ => isTrue trivial
  | .neg a => a.decSafe e l
  | .bin _ a b => @instDecidableAnd _ _ (a.decSafe e l) (b.decSafe e l)
  | .item _ k => @instDecidableAnd _ _ (k.decSafe e l) inferInstance

def AllSafe (e : Env) (l : LEnv) : List Term → Prop
  | [] => True
  | a :: rest => a.safe e l ∧ AllSafe e l rest

instance AllSafe.dec (e : Env) (l : LEnv) : (as : List Term) → Decidable (AllSafe e l as)
  | [] => isTrue trivial
  | a :: rest => @instDecidableAnd _ _ (a.decSafe e l) (AllSafe.dec e l rest)

def evals (e : Env) (l : LEnv) : List Term → List Int
  | [] => []
  | a :: rest => a.eval e l :: evals e l rest

def Source.safe (e : Env) (l : LEnv) : Source → Prop | .range n => n.safe e l | .items _ => True

instance (e : Env) (l : LEnv) (s : Source) : Decidable (s.safe e l) := by
  cases s <;> simp only [Source.safe] <;> infer_instance

def counted (n : Int) : List Int := (List.range n.toNat).map fun (j : Nat) => (j : Int)

def Source.eval (e : Env) (l : LEnv) : Source → List Int | .range n => counted (n.eval e l) | .items xs => l xs

/-- The turns of a loop; `none` is an `IndexError`. -/
def turns (step : Env → LEnv → Option (Env × LEnv)) (i : Nat) : List Int → Env → LEnv → Option (Env × LEnv)
  | [], e, l => some (e, l)
  | j :: rest, e, l => match step (e.set i j) l with
    | some (e, l) => turns step i rest e l
    | none => none

def Test.eval (e : Env) (l : LEnv) (c : Test) : Option Bool :=
  if c.left.safe e l ∧ c.right.safe e l then some (decide (c.rel.holds (c.left.eval e l) (c.right.eval e l))) else none

/-- How many turns a `while` on this test is given: the distance that the test leaves when it is met first. -/
def Rel.room : Rel → Int → Int → Nat
  | .lt, a, b => (b - a).toNat | .le, a, b => (b - a + 1).toNat
  | .gt, a, b => (a - b).toNat | .ge, a, b => (a - b + 1).toNat
  | .eq, _, _ | .ne, _, _ => 0

def Test.room (e : Env) (l : LEnv) (c : Test) : Nat := Rel.room c.rel (c.left.eval e l) (c.right.eval e l)

/-- A `while` of `n` turns at most. `none`: an `IndexError`, or the test still holds after them. What it gives does
not depend on `n` (`whiles_more`): it is what Python's loop gives. -/
def whiles (test : Env → LEnv → Option Bool) (step : Env → LEnv → Option (Env × LEnv)) :
    Nat → Env → LEnv → Option (Env × LEnv)
  | n, e, l => match test e l, n with
    | none, _ => none
    | some false, _ => some (e, l)
    | some true, 0 => none
    | some true, n + 1 => match step e l with
      | some (e, l) => whiles test step n e l
      | none => none

theorem whiles_more {test : Env → LEnv → Option Bool} {step : Env → LEnv → Option (Env × LEnv)} {n : Nat}
    {e : Env} {l : LEnv} {v : Env × LEnv} (h : whiles test step n e l = some v) (m : Nat) :
    whiles test step (n + m) e l = some v := by
  induction n generalizing e l with
  | zero =>
    unfold whiles at h ⊢
    rcases ht : test e l with _ | _ | _ <;> simp_all
  | succ n ih =>
    rw [Nat.add_right_comm]
    unfold whiles at h ⊢
    rcases ht : test e l with _ | _ | _ <;> simp_all
    split at h
    · exact ih h
    · simp at h

/-- Runs a block; a loop body has no `ret` (`Block.plain`). `fail` is an `IndexError`, `ret` receives the
returned value, `next` the slots at the end. -/
def Block.exec {β : Type} (fail : β) (ret : Int → β) : Block → Env → LEnv → (Env → LEnv → β) → β
  | .done, e, l, next => next e l
  | .ret a, e, l, _ => if a.safe e l then ret (a.eval e l) else fail
  | .set x a rest, e, l, next => if a.safe e l then rest.exec fail ret (e.set x (a.eval e l)) l next else fail
  | .new x as rest, e, l, next =>
    if AllSafe e l as then rest.exec fail ret e (l.set x (evals e l as)) next else fail
  | .push x a rest, e, l, next =>
    if a.safe e l then rest.exec fail ret e (l.set x (l x ++ [a.eval e l])) next else fail
  | .ite c yes no rest, e, l, next =>
    if c.left.safe e l ∧ c.right.safe e l then
      if c.rel.holds (c.left.eval e l) (c.right.eval e l)
      then yes.exec fail ret e l fun e l => rest.exec fail ret e l next
      else no.exec fail ret e l fun e l => rest.exec fail ret e l next
    else fail
  | .loop i src body rest, e, l, next =>
    if src.safe e l then
      match turns (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) i (src.eval e l) e l with
      | some (e, l) => rest.exec fail ret e l next
      | none => fail
    else fail
  | .while c body rest, e, l, next =>
    match whiles (fun e l => c.eval e l) (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l))
        (c.room e l) e l with
    | some (e, l) => rest.exec fail ret e l next
    | none => fail

/-- Also what stands for a `while` that is not at its end after the turns of `Test.room`: no accepted function
comes to either. -/
def indexError : PyException := .Raise "IndexError" "list index out of range"

/-- The `IndexError` that Python raises for the index `k`. -/
def indexErrorAt (k : Int) : PyException := pyIndexFault "list index out of range" k

theorem indexErrorAt_near {k : Int} (h : -2 ^ 63 ≤ k ∧ k < 2 ^ 63) : indexErrorAt k = indexError := by
  simp only [indexErrorAt, pyIndexFault, h, and_self, ↓reduceIte]; rfl

/-- For a block that does not return: excluded by `Prog.check`. -/
def noReturn : PyException := .Raise "TypeError" "no return"

def ints (vals : List Plain) : Env := fun x => match vals[x]? with | some (.int n) => n | _ => 0
def lists (vals : List Plain) : LEnv := fun x => match vals[x]? with | some (.ints xs) => xs | _ => []

def Prog.value (fn : Prog) (vals : List Plain) : Except PyException Int :=
  fn.body.exec (.error indexError) .ok (ints vals) (lists vals) fun _ _ => .error noReturn

/-! ## Meaning on the heap -/

abbrev REnv := Nat → Ref (List Int)

def REnv.set (r : REnv) (x : Nat) (v : Ref (List Int)) : REnv := fun y => if y = x then v else r y

section
variable {V : Type} [Storable V (List Int)]

def Term.run (e : Env) (r : REnv) : Term → HeapM V Int
  | .lit n => pure n
  | .var x => pure (e x)
  | .neg a => do return -(← a.run e r)
  | .bin o a b => do
    let m ← a.run e r
    let n ← b.run e r
    return o.eval m n
  | .len xs => do
    let c ← readRef (r xs)
    return (c.length : Int)
  | .item xs k => do
    let k ← k.run e r
    let c ← readRef (r xs)
    if Inside c k then return nth c k else throw (indexErrorAt k)

def runs (e : Env) (r : REnv) : List Term → HeapM V (List Int)
  | [] => pure []
  | a :: rest => do
    let v ← a.run e r
    let vs ← runs e r rest
    return v :: vs

def Source.run (e : Env) (r : REnv) : Source → HeapM V (List Int)
  | .range n => do return counted (← n.run e r)
  | .items xs => readRef (r xs)

def turnsRun (step : Env → REnv → HeapM V (Env × REnv)) (i : Nat) : List Int → Env → REnv → HeapM V (Env × REnv)
  | [], e, r => pure (e, r)
  | j :: rest, e, r => do
    let s ← step (e.set i j) r
    turnsRun step i rest s.1 s.2

def Test.run (e : Env) (r : REnv) (c : Test) : HeapM V Bool := do
  let m ← c.left.run e r
  let n ← c.right.run e r
  return decide (c.rel.holds m n)

def Test.roomRun (e : Env) (r : REnv) (c : Test) : HeapM V Nat := do
  let m ← c.left.run e r
  let n ← c.right.run e r
  return Rel.room c.rel m n

def whilesRun (test : Env → REnv → HeapM V Bool) (step : Env → REnv → HeapM V (Env × REnv)) :
    Nat → Env → REnv → HeapM V (Env × REnv)
  | 0, e, r => do if ← test e r then throw indexError else pure (e, r)
  | n + 1, e, r => do
    if ← test e r then
      let s ← step e r
      whilesRun test step n s.1 s.2
    else pure (e, r)

def Block.run {γ : Type} (ret : Int → HeapM V γ) : Block → Env → REnv → (Env → REnv → HeapM V γ) → HeapM V γ
  | .done, e, r, next => next e r
  | .ret a, e, r, _ => a.run e r >>= ret
  | .set x a rest, e, r, next => do rest.run ret (e.set x (← a.run e r)) r next
  | .new x as rest, e, r, next => do
    let vs ← runs e r as
    let c ← alloc vs
    rest.run ret e (r.set x c) next
  | .push x a rest, e, r, next => do
    let v ← a.run e r
    modifyRef (r x) (· ++ [v])
    rest.run ret e r next
  | .ite c yes no rest, e, r, next => do
    let m ← c.left.run e r
    let n ← c.right.run e r
    if c.rel.holds m n
    then yes.run ret e r fun e r => rest.run ret e r next
    else no.run ret e r fun e r => rest.run ret e r next
  | .loop i src body rest, e, r, next => do
    let js ← src.run e r
    let s ← turnsRun (fun e r => body.run (fun _ => throw indexError) e r fun e r => pure (e, r)) i js e r
    rest.run ret s.1 s.2 next
  | .while c body rest, e, r, next => do
    let n ← c.roomRun e r
    let s ← whilesRun (fun e r => c.run e r)
      (fun e r => body.run (fun _ => throw indexError) e r fun e r => pure (e, r)) n e r
    rest.run ret s.1 s.2 next

def argInts (args : List Arg) : Env := fun x => match args[x]? with | some (.int n) => n | some (.flag b) => ofFlag b | _ => 0
def argRefs (args : List Arg) : REnv := fun x => match args[x]? with | some (.ints r) => r | some (.flags r) => ⟨r.addr⟩ | _ => ⟨0⟩

def Prog.run (fn : Prog) (args : List Arg) : HeapM V Int :=
  fn.body.run pure (argInts args) (argRefs args) fun _ _ => throw noReturn

/-- The same for a function that returns `None`. -/
def Prog.act (fn : Prog) (args : List Arg) : HeapM V Unit :=
  fn.body.run (fun _ => throw noReturn) (argInts args) (argRefs args) fun _ _ => pure ()
end

/-! ## The check -/

/-- The slots that a path has bound. -/
structure Known where
  ints : List Nat
  lists : List Nat
  deriving DecidableEq

def Term.within (k : Known) : Term → Bool
  | .lit _ => true
  | .var x => k.ints.contains x
  | .neg a => a.within k
  | .bin _ a b => a.within k && b.within k
  | .len xs => k.lists.contains xs
  | .item xs i => k.lists.contains xs && i.within k

def Source.within (k : Known) : Source → Bool | .range n => n.within k | .items xs => k.lists.contains xs

inductive Ends | refused | returned | goes (k : Known)
  deriving DecidableEq

def Ends.join : Ends → Ends → Ends
  | .refused, _ | _, .refused => .refused
  | .returned, r | r, .returned => r
  | .goes a, .goes b => .goes ⟨a.ints.filter b.ints.contains, a.lists.filter b.lists.contains⟩

/-- A loop body: neither return nor loop, the target `i` is not bound, and the list that the loop goes
through is not changed. -/
def Block.plain (i : Nat) (src : Source) : Block → Bool
  | .done => true
  | .ret _ | .loop .. | .while .. => false
  | .set x _ rest => x != i && rest.plain i src
  | .new x _ rest | .push x _ rest => x != i && src != .items x && rest.plain i src
  | .ite _ a b rest => a.plain i src && b.plain i src && rest.plain i src

/-- `arity` is the number of parameters: a list parameter is never bound again. -/
def Block.ends (arity : Nat) : Block → Known → Ends
  | .done, k => .goes k
  | .ret a, k => if a.within k then .returned else .refused
  | .set x a rest, k =>
    if a.within k && !k.lists.contains x then rest.ends arity { k with ints := x :: k.ints } else .refused
  | .new x as rest, k =>
    if as.all (·.within k) && !k.ints.contains x && decide (arity ≤ x) then
      rest.ends arity { k with lists := x :: k.lists } else .refused
  | .push x a rest, k => if a.within k && k.lists.contains x then rest.ends arity k else .refused
  | .ite c yes no rest, k =>
    if c.left.within k && c.right.within k then
      match (yes.ends arity k).join (no.ends arity k) with
      | .refused => .refused
      | .returned => if rest = .done then .returned else .refused
      | .goes k => rest.ends arity k
    else .refused
  | .loop i src body rest, k =>
    if src.within k && !k.ints.contains i && !k.lists.contains i && body.plain i src then
      match body.ends arity { k with ints := i :: k.ints } with
      | .goes _ => rest.ends arity k
      | _ => .refused
    else .refused
  | .while c body rest, k =>
    if c.left.within k && c.right.within k then
      match body.ends arity k with
      | .goes _ => rest.ends arity k
      | _ => .refused
    else .refused

def Term.reads : Term → List Nat
  | .lit _ | .var _ => []
  | .neg a => a.reads
  | .bin _ a b => a.reads ++ b.reads
  | .len xs => [xs]
  | .item xs k => k.reads ++ [xs]

def Term.lens : Term → Bool
  | .lit _ | .var _ => false
  | .neg a | .item _ a => a.lens
  | .bin _ a b => a.lens || b.lens
  | .len _ => true

/-- Every term of a block, in the order of the text. `for x in xs` counts as a read of `xs`. -/
def Block.terms : Block → List Term
  | .done => []
  | .ret a => [a]
  | .set _ a rest | .push _ a rest => a :: rest.terms
  | .new _ as rest => as ++ rest.terms
  | .ite c a b rest => c.left :: c.right :: (a.terms ++ b.terms ++ rest.terms)
  | .loop _ (.range n) body rest => n :: (body.terms ++ rest.terms)
  | .loop _ (.items xs) body rest => .item xs (.lit 0) :: (body.terms ++ rest.terms)
  | .while c body rest => c.left :: c.right :: (body.terms ++ rest.terms)

def Block.pushes : Block → List Nat
  | .done | .ret _ => []
  | .set _ _ rest | .new _ _ rest => rest.pushes
  | .push x _ rest => x :: rest.pushes
  | .ite _ a b rest => a.pushes ++ b.pushes ++ rest.pushes
  | .loop _ _ body rest | .while _ body rest => body.pushes ++ rest.pushes

def Block.news : Block → Bool
  | .done | .ret _ => false
  | .set _ _ rest | .push _ _ rest => rest.news
  | .new .. => true
  | .ite _ a b rest => a.news || b.news || rest.news
  | .loop _ _ body rest | .while _ body rest => body.news || rest.news

/-- The loops of a block: does it have one, and one over `range`? -/
def Block.loops (ranges : Bool) : Block → Bool
  | .done | .ret _ => false
  | .set _ _ rest | .push _ _ rest | .new _ _ rest => rest.loops ranges
  | .ite _ a b rest => a.loops ranges || b.loops ranges || rest.loops ranges
  | .loop _ (.range _) _ _ => true
  | .loop _ (.items _) body rest | .while _ body rest => !ranges || body.loops ranges || rest.loops ranges

def Prog.arity (fn : Prog) : Nat := fn.params.length

/-- The parameters read and written, in the order of the text; what the function made itself is its own. -/
def Prog.reads (fn : Prog) : List Place :=
  ((fn.body.terms.flatMap (·.reads)).filter (· < fn.arity)).map .param
def Prog.writes (fn : Prog) : List Place := (fn.body.pushes.filter (· < fn.arity)).map .param

def Prog.needs (fn : Prog) : List Fact :=
  typeFacts [] 0 fn.params
    ++ (if fn.body.terms.any (·.lens) then [.builtinLen] else [])
    ++ (if fn.body.loops true then [.builtinRange] else [])
    ++ (if fn.body.pushes = [] then [] else [.appendSucceeds])
    ++ (if fn.body.news then [.newUnobserved] else [])

def slots (t : Ty) (ps : List Ty) : List Nat := (List.range ps.length).filter fun x => ps[x]? == some t

def Prog.known (fn : Prog) : Known := ⟨slots .int fn.params, slots .ints fn.params⟩

def Prog.ends (fn : Prog) : Ends := fn.body.ends fn.arity fn.known

def Block.returns : Block → Bool
  | .done => false
  | .ret _ => true
  | .set _ _ rest | .push _ _ rest | .new _ _ rest => rest.returns
  | .ite _ a b rest => a.returns || b.returns || rest.returns
  | .loop _ _ body rest | .while _ body rest => body.returns || rest.returns

/-- Every path ends as the type says, and no parameter is a list of lists. -/
def Prog.closed (fn : Prog) : Bool :=
  fn.params.all (· != .rows) &&
    if fn.unit then fn.ends != .refused && !fn.body.returns else fn.ends == .returned

/-- The caller can see nothing but the returned integer. -/
def Prog.pure (fn : Prog) : Bool := !fn.unit && fn.body.pushes.all (fn.arity ≤ ·)

/-- What the proof about an emitted heap definition covers. -/
def Prog.plainHeap (fn : Prog) : Bool := !fn.body.loops false

def Prog.check (fn : Prog) (c : Certificate) : Bool :=
  fn.closed && c.facts == fn.needs && c.reads == fn.reads && c.writes == fn.writes
    && (match c.mode with | .value => fn.pure | .heap => fn.plainHeap)

/-! ## What an accepted certificate gives -/

theorem check_spec {fn : Prog} {c : Certificate} (h : fn.check c = true) :
    fn.closed = true ∧ c.facts = fn.needs ∧ c.reads = fn.reads ∧ c.writes = fn.writes ∧
      (c.mode = .value → fn.pure = true) := by
  simp only [Prog.check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc, hf⟩, hr⟩, hw⟩, hm⟩ := h
  exact ⟨hc, hf, hr, hw, fun hv => by rw [hv] at hm; exact hm⟩

section
variable {V : Type} [Storable V (List Int)]

/-- `K` comes after `H`, and what `H` holds is still there. -/
def Kept (H K : Heap V) : Prop := H.next ≤ K.next ∧ ∀ q < H.next, K.store q = H.store q

/-- The slots on the contents (`e`, `l`) and on the heap (`e'`, `r`, `K`) agree where `k` says. A list from
the slot `n` on was made after `H`, and no other slot names it. -/
structure Agree (n : Nat) (H K : Heap V) (k : Known) (e e' : Env) (l : LEnv) (r : REnv) : Prop where
  kept : Kept H K
  ints : ∀ x ∈ k.ints, e x = e' x
  lists : ∀ x ∈ k.lists, Cell K (r x) (l x)
  mine : ∀ x ∈ k.lists, n ≤ x → H.next ≤ (r x).addr
  apart : ∀ x ∈ k.lists, ∀ y ∈ k.lists, n ≤ x → y ≠ x → (r y).addr ≠ (r x).addr

variable {n : Nat} {H K : Heap V} {k : Known} {e e' : Env} {l : LEnv} {r : REnv}

theorem Agree.weaken (h : Agree n H K k e e' l r) {k' : Known} (hi : k'.ints ⊆ k.ints)
    (hl : k'.lists ⊆ k.lists) : Agree n H K k' e e' l r :=
  ⟨h.kept, fun x hx => h.ints x (hi hx), fun x hx => h.lists x (hl hx), fun x hx => h.mine x (hl hx),
    fun x hx y hy => h.apart x (hl hx) y (hl hy)⟩

theorem Agree.setInt (h : Agree n H K k e e' l r) (x : Nat) (v : Int) :
    Agree n H K { k with ints := x :: k.ints } (e.set x v) (e'.set x v) l r := by
  refine ⟨h.kept, fun y hy => ?_, h.lists, h.mine, h.apart⟩
  by_cases hx : y = x
  · simp [Env.set, hx]
  · simpa [Env.set, hx] using h.ints y ((List.mem_cons.mp hy).resolve_left hx)

theorem cell_next {r : Ref (List Int)} {xs : List Int} (h : Cell K r xs) : r.addr < K.next := by
  obtain ⟨v, hv, _⟩ := h
  by_contra hn
  rw [K.wf r.addr (Nat.le_of_not_lt hn)] at hv
  simp at hv

theorem Agree.new (h : Agree n H K k e e' l r) (x : Nat) (vs : List Int) :
    ∃ c K', runFrom (alloc vs) K = (.ok c, K') ∧
      Agree n H K' { k with lists := x :: k.lists } e e' (l.set x vs) (r.set x c) := by
  refine ⟨⟨K.next⟩, _, rfl, ?_⟩
  have old : ∀ y ∈ k.lists, (r y).addr < K.next := fun y hy => cell_next (h.lists y hy)
  refine ⟨⟨h.kept.1.trans (Nat.le_succ _), fun q hq => ?_⟩, h.ints, fun y hy => ?_, fun y hy hn => ?_,
    fun y hy z hz hn ne => ?_⟩
  · have : q ≠ K.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le hq h.kept.1)
    simpa [Store.update, this] using h.kept.2 q hq
  · by_cases hx : y = x
    · exact ⟨_, by simp [REnv.set, hx, Store.update]; rfl, by simp [LEnv.set, hx, Storable.project_inject]⟩
    · have hy := (List.mem_cons.mp hy).resolve_left hx
      obtain ⟨v, hv, hp⟩ := h.lists y hy
      exact ⟨v, by simpa [REnv.set, hx, Store.update, Nat.ne_of_lt (old y hy)] using hv,
        by simpa [LEnv.set, hx] using hp⟩
  · by_cases hx : y = x
    · simpa [REnv.set, hx] using h.kept.1
    · simpa [REnv.set, hx] using h.mine y ((List.mem_cons.mp hy).resolve_left hx) hn
  · by_cases hx : y = x
    · subst hx
      simpa [REnv.set, ne] using Nat.ne_of_lt (old z ((List.mem_cons.mp hz).resolve_left ne))
    · have hy := (List.mem_cons.mp hy).resolve_left hx
      by_cases hw : z = x
      · simpa [REnv.set, hw, hx] using (Nat.ne_of_lt (old y hy)).symm
      · simpa [REnv.set, hw, hx] using h.apart y hy z ((List.mem_cons.mp hz).resolve_left hw) hn ne

theorem Agree.push (h : Agree n H K k e e' l r) {x : Nat} (hx : x ∈ k.lists) (hn : n ≤ x) (v : Int) :
    ∃ K', runFrom (modifyRef (r x) (· ++ [v])) K = (.ok (), K') ∧
      Agree n H K' k e e' (l.set x (l x ++ [v])) r := by
  simp only [modifyRef]
  rw [runFrom_bind (read_cell (h.lists x hx))]
  refine ⟨_, rfl, ⟨⟨h.kept.1.trans (Nat.le_max_left _ _), fun q hq => ?_⟩, h.ints, fun y hy => ?_, h.mine, h.apart⟩⟩
  · have : q ≠ (r x).addr := Nat.ne_of_lt (Nat.lt_of_lt_of_le hq (h.mine x hx hn))
    simpa [Store.update, this] using h.kept.2 q hq
  · by_cases hy' : y = x
    · subst hy'
      exact ⟨_, by simp [Store.update]; rfl, by simp [LEnv.set, Storable.project_inject]⟩
    · obtain ⟨w, hw, hp⟩ := h.lists y hy
      exact ⟨w, by simpa [Store.update, h.apart x hx y hy hn hy'] using hw, by simpa [LEnv.set, hy'] using hp⟩

/-- The exception of a term that is not safe: of its first index outside. -/
def Term.fault (e : Env) (l : LEnv) : Term → PyException
  | .neg a => a.fault e l
  | .bin _ a b => if a.safe e l then b.fault e l else a.fault e l
  | .item _ k => if k.safe e l then indexErrorAt (k.eval e l) else k.fault e l
  | .lit _ | .var _ | .len _ => indexError

def faults (e : Env) (l : LEnv) : List Term → PyException
  | [] => indexError
  | a :: rest => if a.safe e l then faults e l rest else a.fault e l

def Source.fault (e : Env) (l : LEnv) : Source → PyException | .range n => n.fault e l | .items _ => indexError

def Test.fault (e : Env) (l : LEnv) (c : Test) : PyException :=
  if c.left.safe e l then c.right.fault e l else c.left.fault e l

/-- An `IndexError` of an index outside of its list. -/
def Fault (x : PyException) : Prop := ∃ k, x = indexErrorAt k

theorem Fault.any : Fault indexError := ⟨0, rfl⟩

theorem Term.fault_index (e : Env) (l : LEnv) (a : Term) : Fault (a.fault e l) := by
  induction a with
  | lit | var | len => exact .any
  | neg a ih => exact ih
  | bin o a b ia ib => simp only [Term.fault]; split <;> assumption
  | item xs k ih => simp only [Term.fault]; split <;> [exact ⟨_, rfl⟩; exact ih]

theorem faults_index (e : Env) (l : LEnv) (as : List Term) : Fault (faults e l as) := by
  induction as with
  | nil => exact .any
  | cons a rest ih => simp only [faults]; split <;> [exact ih; exact a.fault_index e l]

theorem Source.fault_index (e : Env) (l : LEnv) (s : Source) : Fault (s.fault e l) := by
  cases s <;> [exact Term.fault_index ..; exact .any]

theorem Test.fault_index (e : Env) (l : LEnv) (c : Test) : Fault (c.fault e l) := by
  simp only [Test.fault]; split <;> exact Term.fault_index ..

/-- A term on the heap: its value, or the `IndexError`; the heap stays. -/
theorem term_run (h : Agree n H K k e e' l r) (a : Term) (ha : a.within k = true) :
    runFrom (a.run e' r) K = (if a.safe e l then .ok (a.eval e l) else .error (a.fault e l), K) := by
  induction a with
  | lit m => rfl
  | var x => simp [Term.run, Term.safe, Term.eval, h.ints x (by simpa [Term.within] using ha), runFrom_pure]
  | neg a ih =>
    have := ih ha
    simp only [Term.run, Term.safe, Term.eval, Term.fault]
    split at this <;> simp_all only [↓reduceIte]
    · rw [runFrom_bind this]; rfl
    · rw [runFrom_error this]
  | bin o a b iha ihb =>
    simp only [Term.within, Bool.and_eq_true] at ha
    have ia := iha ha.1
    have ib := ihb ha.2
    simp only [Term.run, Term.safe, Term.eval, Term.fault]
    split at ia
    · rw [runFrom_bind ia]
      split at ib
      · rw [runFrom_bind ib]; simp_all [runFrom_pure]
      · rw [runFrom_error ib]; simp_all
    · rw [runFrom_error ia]; simp_all
  | len xs =>
    simp only [Term.run]
    rw [runFrom_bind (read_cell (h.lists xs (by simpa [Term.within] using ha)))]
    simp [Term.safe, Term.eval, runFrom_pure]
  | item xs i ih =>
    simp only [Term.within, Bool.and_eq_true] at ha
    have ii := ih ha.2
    simp only [Term.run, Term.safe, Term.eval, Term.fault]
    split at ii
    · rw [runFrom_bind ii, runFrom_bind (read_cell (h.lists xs (by simpa using ha.1)))]
      by_cases hi : Inside (l xs) (i.eval e l) <;> simp_all [runFrom_pure]; rfl
    · rw [runFrom_error ii]; simp_all

theorem terms_run (h : Agree n H K k e e' l r) (as : List Term) (ha : as.all (·.within k) = true) :
    runFrom (runs e' r as) K = (if AllSafe e l as then .ok (evals e l as) else .error (faults e l as), K) := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ha
    have ia := term_run h a ha.1
    have ir := ih ha.2
    simp only [runs, AllSafe, evals, faults]
    split at ia
    · rw [runFrom_bind ia]
      split at ir
      · rw [runFrom_bind ir]; simp_all [runFrom_pure]
      · rw [runFrom_error ir]; simp_all
    · rw [runFrom_error ia]; simp_all

theorem source_run (h : Agree n H K k e e' l r) (s : Source) (hs : s.within k = true) :
    runFrom (s.run e' r) K = (if s.safe e l then .ok (s.eval e l) else .error (s.fault e l), K) := by
  cases s with
  | range a =>
    have := term_run h a hs
    simp only [Source.run, Source.safe, Source.eval, Source.fault]
    split at this
    · rw [runFrom_bind this]; simp_all [runFrom_pure]
    · rw [runFrom_error this]; simp_all
  | items xs => simpa [Source.run, Source.safe, Source.eval] using read_cell (h.lists xs (by simpa [Source.within] using hs))

theorem join_goes {a b : Ends} (h : a.join b ≠ .refused) {side : Ends} {after : Known} (hs : side = .goes after)
    (from_ : side = a ∨ side = b) :
    ∃ mid, a.join b = .goes mid ∧ mid.ints ⊆ after.ints ∧ mid.lists ⊆ after.lists := by
  subst hs
  rcases from_ with rfl | rfl
  · cases b <;> simp_all [Ends.join]
  · cases a <;> simp_all [Ends.join]
    exact ⟨fun x hx => by simpa using (List.mem_filter.mp hx).2, fun x hx => by simpa using (List.mem_filter.mp hx).2⟩

theorem ends_mono (b : Block) {k after : Known} (h : b.ends n k = .goes after) :
    k.ints ⊆ after.ints ∧ k.lists ⊆ after.lists := by
  induction b generalizing k after with
  | done => simp only [Block.ends, Ends.goes.injEq] at h; subst h; exact ⟨fun _ h => h, fun _ h => h⟩
  | ret a => simp only [Block.ends] at h; split at h <;> simp at h
  | set x a rest ih =>
    simp only [Block.ends] at h
    split at h
    · exact ⟨fun y hy => (ih h).1 (List.mem_cons_of_mem _ hy), (ih h).2⟩
    · simp at h
  | new x as rest ih =>
    simp only [Block.ends] at h
    split at h
    · exact ⟨(ih h).1, fun y hy => (ih h).2 (List.mem_cons_of_mem _ hy)⟩
    · simp at h
  | push x a rest ih =>
    simp only [Block.ends] at h
    split at h
    · exact ih h
    · simp at h
  | ite c yes no rest iy ino ir =>
    simp only [Block.ends] at h
    split at h
    on_goal 2 => simp at h
    split at h
    · simp at h
    · split at h <;> simp at h
    · next mid hj =>
      have sides : k.ints ⊆ mid.ints ∧ k.lists ⊆ mid.lists := by
        cases ha : yes.ends n k <;> cases hb : no.ends n k <;> simp [ha, hb, Ends.join] at hj
        · subst hj; exact ino hb
        · subst hj; exact iy ha
        · subst hj
          exact ⟨fun z hz => List.mem_filter.mpr ⟨(iy ha).1 hz, by simpa using (ino hb).1 hz⟩,
            fun z hz => List.mem_filter.mpr ⟨(iy ha).2 hz, by simpa using (ino hb).2 hz⟩⟩
      exact ⟨sides.1.trans (ir h).1, sides.2.trans (ir h).2⟩
  | loop i src body rest _ ir =>
    simp only [Block.ends] at h
    split at h
    · split at h
      · exact ir h
      · simp at h
    · simp at h
  | «while» c body rest _ ir =>
    simp only [Block.ends] at h
    split at h
    · split at h
      · exact ir h
      · simp at h
    · simp at h

theorem test_run (h : Agree n H K k e e' l r) (c : Test) (ha : c.left.within k = true) (hb : c.right.within k = true) :
    runFrom (c.run e' r) K = (match c.eval e l with | some b => .ok b | none => .error (c.fault e l), K) := by
  have ia := term_run h c.left ha
  have ib := term_run h c.right hb
  simp only [Test.run, Test.eval, Test.fault]
  split at ia
  · rw [runFrom_bind ia]
    split at ib
    · rw [runFrom_bind ib]; simp_all [runFrom_pure]
    · rw [runFrom_error ib]; simp_all
  · rw [runFrom_error ia]; simp_all

/-- The count of the turns; it fails where the test does. -/
theorem room_run (h : Agree n H K k e e' l r) (c : Test) (ha : c.left.within k = true) (hb : c.right.within k = true) :
    runFrom (c.roomRun e' r) K =
      (match c.eval e l with | some _ => .ok (c.room e l) | none => .error (c.fault e l), K) := by
  have ia := term_run h c.left ha
  have ib := term_run h c.right hb
  simp only [Test.roomRun, Test.eval, Test.room, Test.fault]
  split at ia
  · rw [runFrom_bind ia]
    split at ib
    · rw [runFrom_bind ib]; simp_all [runFrom_pure]
    · rw [runFrom_error ib]; simp_all
  · rw [runFrom_error ia]; simp_all

/-- The outcome of a block on the contents and the one on the heap are related as soon as its three ways to
end are: an index outside of its list, a return, and the end of the block. -/
theorem exec_run {β γ : Type} {P : β → Except PyException γ × Heap V → Prop} {fail : β} {ret : Int → β}
    {ret' : Int → HeapM V γ} (hf : ∀ x K, Fault x → Kept H K → P fail (.error x, K))
    (hr : ∀ v K, Kept H K → P (ret v) (runFrom (ret' v) K)) (b : Block) {next : Env → LEnv → β}
    {next' : Env → REnv → HeapM V γ} (h : Agree n H K k e e' l r) (own : b.pushes.all (n ≤ ·) = true)
    (ok : b.ends n k ≠ .refused)
    (hn : ∀ after, b.ends n k = .goes after → ∀ K e e' l r, Agree n H K after e e' l r →
      P (next e l) (runFrom (next' e' r) K)) :
    P (b.exec fail ret e l next) (runFrom (b.run ret' e' r next') K) := by
  induction b generalizing β γ K k e e' l r next next' with
  | done => exact hn k rfl K e e' l r h
  | ret a =>
    simp only [Block.ends] at ok
    split at ok
    on_goal 2 => exact absurd rfl ok
    next ha =>
    have := term_run h a ha
    simp only [Block.exec, Block.run]
    split at this
    · next s => rw [runFrom_bind this, ite_eq_left s]; exact hr _ _ h.kept
    · next s => rw [runFrom_error this, ite_eq_right s]; exact hf _ _ (Term.fault_index ..) h.kept
  | set x a rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    have := term_run h a hc.1
    simp only [Block.exec, Block.run]
    split at this
    · next s => rw [runFrom_bind this, ite_eq_left s]; exact ih hf hr (h.setInt x _) own ok hn
    · next s => rw [runFrom_error this, ite_eq_right s]; exact hf _ _ (Term.fault_index ..) h.kept
  | new x as rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    have := terms_run h as hc.1.1
    simp only [Block.exec, Block.run]
    split at this
    · next s =>
      obtain ⟨c, K', hK, h'⟩ := h.new x (evals e l as)
      rw [runFrom_bind this, runFrom_bind hK, ite_eq_left s]
      exact ih hf hr h' own ok hn
    · next s => rw [runFrom_error this, ite_eq_right s]; exact hf _ _ (faults_index ..) h.kept
  | push x a rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    simp only [Block.pushes, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at own
    have := term_run h a hc.1
    simp only [Block.exec, Block.run]
    split at this
    · next s =>
      obtain ⟨K', hK, h'⟩ := h.push (by simpa using hc.2) own.1 (a.eval e l)
      rw [runFrom_bind this, runFrom_bind hK, ite_eq_left s]
      exact ih hf hr h' own.2 ok hn
    · next s => rw [runFrom_error this, ite_eq_right s]; exact hf _ _ (Term.fault_index ..) h.kept
  | ite c yes no rest iy ino ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    simp only [Block.pushes, List.all_append, Bool.and_eq_true] at own
    -- What follows the branches, from any state that a branch leaves.
    have follow : ∀ {side : Ends} {after : Known}, side = .goes after →
        (side = yes.ends n k ∨ side = no.ends n k) → ∀ K e e' l r, Agree n H K after e e' l r →
        P (rest.exec fail ret e l next) (runFrom (rest.run ret' e' r next') K) := by
      intro side after hs from_ K e e' l r hu
      obtain ⟨mid, hj, hi, hl⟩ := join_goes (fun e => ok (by rw [e])) hs from_
      simp only [hj] at ok hn
      exact ir hf hr (hu.weaken hi hl) own.2 ok hn
    have sides : yes.ends n k ≠ .refused ∧ no.ends n k ≠ .refused := by
      constructor <;> intro e <;> refine ok ?_
      · rw [e]; rfl
      · rw [e]; cases yes.ends n k <;> rfl
    have ha := term_run h c.left hc.1
    have hb := term_run h c.right hc.2
    simp only [Block.exec, Block.run]
    split at ha
    on_goal 2 => next s => rw [runFrom_error ha, ite_eq_right (fun t => s t.1)]; exact hf _ _ (Term.fault_index ..) h.kept
    next sa =>
    rw [runFrom_bind ha]
    split at hb
    on_goal 2 => next s => rw [runFrom_error hb, ite_eq_right (fun t => s t.2)]; exact hf _ _ (Term.fault_index ..) h.kept
    next sb =>
    rw [runFrom_bind hb, ite_eq_left ⟨sa, sb⟩]
    split
    · exact iy hf hr h own.1.1 sides.1 fun after ha => follow ha (.inl rfl)
    · exact ino hf hr h own.1.2 sides.2 fun after ha => follow ha (.inr rfl)
  | loop i src body rest ib ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    simp only [Block.pushes, List.all_append, Bool.and_eq_true] at own
    cases hb : body.ends n { k with ints := i :: k.ints } with
    | refused | returned => simp [hb] at ok
    | goes after =>
    simp only [hb] at ok hn
    have hs := source_run h src hc.1.1.1
    simp only [Block.exec, Block.run]
    split at hs
    on_goal 2 => next s => rw [runFrom_error hs, ite_eq_right s]; exact hf _ _ (Source.fault_index ..) h.kept
    next s =>
    rw [runFrom_bind hs, ite_eq_left s]
    generalize src.eval e l = js
    -- One turn, then the others: both stop at the same index, or both go on and agree.
    have key : ∀ K e e' l r, Agree n H K k e e' l r →
        match turns (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) i js e l,
          runFrom (turnsRun (fun e r => body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) i js e' r) K with
        | none, (.error x, K) => Fault x ∧ Kept H K
        | some (e, l), (.ok (e', r), K) => Agree n H K k e e' l r
        | _, _ => False := by
      clear hn ok hs
      induction js with
      | nil => exact fun K e e' l r h => h
      | cons j js ij =>
        intro K e e' l r h
        have one := ib (P := fun (o : Option (Env × LEnv)) (o' : Except PyException (Env × REnv) × Heap V) =>
            match o, o' with
            | none, (.error x, K) => Fault x ∧ Kept H K
            | some (e, l), (.ok (e', r), K) => Agree n H K k e e' l r
            | _, _ => False) (fail := none) (ret := fun _ => none) (ret' := fun _ => throw indexError)
          (next := fun e l => some (e, l)) (next' := fun e r => Pure.pure (e, r)) (fun _ _ f h => ⟨f, h⟩) (fun _ _ h => ⟨.any, h⟩)
          (h.setInt i j) own.1 (by simp [hb]) fun after' ha K e e' l r hu =>
            hu.weaken (fun x hx => (ends_mono body ha).1 (List.mem_cons_of_mem _ hx)) (ends_mono body ha).2
        simp only [turns, turnsRun]
        revert one
        generalize body.exec none (fun _ => none) (e.set i j) l (fun e l => some (e, l)) = o
        rcases ho : runFrom (body.run (fun _ => throw indexError) (e'.set i j) r fun e r => Pure.pure (e, r)) K
          with ⟨x | ⟨u, w⟩, L⟩
        · rw [runFrom_error ho]
          cases o with
          | none => exact id
          | some v => exact False.elim
        · rw [runFrom_bind ho]
          cases o with
          | none => exact False.elim
          | some v => exact ij L v.1 u v.2 w
    have key := key K e e' l r h
    revert key
    rcases ho : runFrom (turnsRun (fun e r => body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r))
      i js e' r) K with ⟨x | ⟨u, w⟩, L⟩
    · rw [runFrom_error ho]
      cases turns (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) i js e l with
      | none => rintro ⟨f, kept⟩; exact hf _ _ f kept
      | some v => exact False.elim
    · rw [runFrom_bind ho]
      cases ht : turns (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) i js e l with
      | none => exact False.elim
      | some v => exact fun a => ir hf hr a own.2 ok hn
  | «while» c body rest ib ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    simp only [Block.pushes, List.all_append, Bool.and_eq_true] at own
    cases hb : body.ends n k with
    | refused | returned => simp [hb] at ok
    | goes after =>
    simp only [hb] at ok hn
    have hs := room_run h c hc.1 hc.2
    simp only [Block.exec, Block.run]
    cases hT : c.eval e l with
    | none =>
      rw [hT] at hs
      have stop : ∀ step n, whiles (fun e l => c.eval e l) step n e l = none := fun step n => by
        unfold whiles; simp only [hT]
      rw [runFrom_error hs, stop]
      exact hf _ _ (Test.fault_index ..) h.kept
    | some b =>
    rw [hT] at hs
    rw [runFrom_bind hs]
    clear hT hs
    generalize c.room e l = m
    let R : Option (Env × LEnv) → Except PyException (Env × REnv) × Heap V → Prop := fun
      | none, (.error x, K) => Fault x ∧ Kept H K
      | some (e, l), (.ok (e', r), K) => Agree n H K k e e' l r
      | _, _ => False
    have key : ∀ K e e' l r, Agree n H K k e e' l r →
        R (whiles (fun e l => c.eval e l) (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) m e l)
          (runFrom (whilesRun (fun e r => c.run e r)
            (fun e r => body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) m e' r) K) := by
      clear hn ok
      induction m with
      | zero =>
        intro K e e' l r h
        have ht := test_run h c hc.1 hc.2
        unfold whiles
        simp only [whilesRun]
        rcases hT : c.eval e l with _ | _ | _ <;> rw [hT] at ht
        · rw [runFrom_error ht]; exact ⟨c.fault_index e l, h.kept⟩
        · rw [runFrom_bind ht]; exact h
        · rw [runFrom_bind ht]; exact ⟨.any, h.kept⟩
      | succ m im =>
        intro K e e' l r h
        have ht := test_run h c hc.1 hc.2
        unfold whiles
        simp only [whilesRun]
        rcases hT : c.eval e l with _ | _ | _ <;> rw [hT] at ht
        · rw [runFrom_error ht]; exact ⟨c.fault_index e l, h.kept⟩
        · rw [runFrom_bind ht]; exact h
        · rw [runFrom_bind ht]
          have one := ib (P := R) (fail := none) (ret := fun _ => none) (ret' := fun _ => throw indexError)
            (next := fun e l => some (e, l)) (next' := fun e r => Pure.pure (e, r)) (fun _ _ f h => ⟨f, h⟩)
            (fun _ _ h => ⟨.any, h⟩) h own.1 (by simp [hb]) fun after' ha K e e' l r hu =>
              hu.weaken (ends_mono body ha).1 (ends_mono body ha).2
          simp only [↓reduceIte]
          revert one
          generalize body.exec none (fun _ => none) e l (fun e l => some (e, l)) = o
          rcases ho : runFrom (body.run (fun _ => throw indexError) e' r fun e r => Pure.pure (e, r)) K
            with ⟨x | ⟨u, w⟩, L⟩
          · rw [runFrom_error ho]
            cases o with
            | none => exact id
            | some v => exact False.elim
          · rw [runFrom_bind ho]
            cases o with
            | none => exact False.elim
            | some v => exact im L v.1 u v.2 w
    have key := key K e e' l r h
    revert key
    rcases ho : runFrom (whilesRun (fun e r => c.run e r)
      (fun e r => body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) m e' r) K with ⟨x | ⟨u, w⟩, L⟩
    · rw [runFrom_error ho]
      cases whiles (fun e l => c.eval e l) (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) m e l with
      | none => rintro ⟨f, kept⟩; exact hf _ _ f kept
      | some v => exact False.elim
    · rw [runFrom_bind ho]
      cases whiles (fun e l => c.eval e l) (fun e l => body.exec none (fun _ => none) e l fun e l => some (e, l)) m e l with
      | none => exact False.elim
      | some v => exact fun a => ir hf hr a own.2 ok hn

/-! ### Value mode -/

theorem args_agree {ps : List Ty} {vals : List Plain} {args : List Arg}
    [Storable V (List (Ref (List Int)))] (s : List.Forall₂ (Shows H) args vals)
    (hf : List.Forall₂ Plain.fits vals ps) (e : Env) (l : LEnv) (hi : ∀ x ∈ slots .int ps, e x = ints vals x)
    (hl : ∀ x ∈ slots .ints ps, l x = lists vals x) :
    Agree ps.length H H ⟨slots .int ps, slots .ints ps⟩ e (argInts args) l (argRefs args) := by
  have small : ∀ x ∈ slots .ints ps, x < ps.length := fun x hx => by simp [slots] at hx; exact hx.1
  refine ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx hn => absurd (small x hx) (Nat.not_lt.mpr hn), fun x hx _ _ hn => absurd (small x hx) (Nat.not_lt.mpr hn)⟩
  · rw [hi x hx]
    obtain ⟨p, hp, ok⟩ := fits_get hf (t := .int) (x := x) (by simp [slots] at hx; exact hx.2)
    obtain ⟨a, ha, sh⟩ := shows_get s hp
    cases sh <;> simp [Plain.fits] at ok
    simp [ints, argInts, ha, hp]
  · rw [hl x hx]
    obtain ⟨p, hp, ok⟩ := fits_get hf (t := .ints) (x := x) (by simp [slots] at hx; exact hx.2)
    obtain ⟨a, ha, sh⟩ := shows_get s hp
    cases sh <;> simp [Plain.fits] at ok
    case ints r xs c => simpa [lists, argRefs, ha, hp] using c

/-- The end `o'` on the heap is the end `o` on the contents, which does not say of which index an `IndexError` is. -/
def Ended (o o' : Except PyException Int) : Prop :=
  o' = o ∨ (o = .error indexError ∧ ∃ x, o' = .error x ∧ Fault x)

theorem Ended.ok {n : Int} {o : Except PyException Int} (h : Ended (.ok n) o) : o = .ok n := by
  rcases h with h | ⟨h, -⟩ <;> [exact h; cases h]

/-- Value mode is right, and making a list on the heap or not cannot be told apart by the caller: whatever
the aliases between the arguments, the function on the heap ends as the function on the contents, with the
same integer or an `IndexError` as well, and every cell that was there holds what it held. What `e` and `l` hold
elsewhere than at the parameters does not matter: no unbound name is read. -/
theorem value_sound_from [Storable V (List (Ref (List Int)))] {fn : Prog} {c : Certificate} (h : fn.check c = true)
    (hv : c.mode = .value) {args : List Arg} {vals : List Plain} (s : List.Forall₂ (Shows H) args vals)
    (hf : List.Forall₂ Plain.fits vals fn.params) (e : Env) (l : LEnv)
    (hi : ∀ x ∈ slots .int fn.params, e x = ints vals x) (hl : ∀ x ∈ slots .ints fn.params, l x = lists vals x)
    (last : Env → LEnv → Except PyException Int) :
    ∃ o K, runFrom (fn.run args) H = (o, K) ∧ Kept H K ∧ Ended (fn.body.exec (.error indexError) .ok e l last) o := by
  obtain ⟨hc, -, -, -, hp⟩ := check_spec h
  have hp := hp hv
  simp only [Prog.pure, Bool.and_eq_true, Bool.not_eq_true'] at hp
  simp only [Prog.closed, hp.1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, Prog.ends] at hc
  exact exec_run (P := fun o o' => ∃ o₁ K, o' = (o₁, K) ∧ Kept H K ∧ Ended o o₁)
    (fun x K f hK => ⟨_, K, rfl, hK, .inr ⟨rfl, x, rfl, f⟩⟩) (fun v K hK => ⟨_, K, rfl, hK, .inl rfl⟩) fn.body (args_agree s hf e l hi hl) hp.2
    (by rw [Prog.known, Prog.arity] at hc; simp [hc.2]) (by rw [Prog.known, Prog.arity] at hc; simp [hc.2])

theorem value_sound [Storable V (List (Ref (List Int)))] {fn : Prog} {c : Certificate} (h : fn.check c = true)
    (hv : c.mode = .value) {args : List Arg} {vals : List Plain} (s : List.Forall₂ (Shows H) args vals)
    (hf : List.Forall₂ Plain.fits vals fn.params) :
    ∃ o K, runFrom (fn.run args) H = (o, K) ∧ Kept H K ∧ Ended (fn.value vals) o :=
  value_sound_from h hv s hf _ _ (fun _ _ => rfl) (fun _ _ => rfl) _

/-! ### Heap mode: only the declared places are written -/

/-- `K` comes after `H` and differs from it, on the cells of `H`, only where a list parameter of `w` is. -/
def Framed (n : Nat) (w : List Nat) (r₀ : REnv) (H K : Heap V) : Prop :=
  H.next ≤ K.next ∧ ∀ q < H.next, K.store q ≠ H.store q → ∃ x ∈ w, x < n ∧ (r₀ x).addr = q

/-- The parameters keep their cells, and the lists made here are new. -/
def Mine (n : Nat) (r₀ : REnv) (H : Heap V) (k : Known) (r : REnv) : Prop :=
  (∀ x < n, r x = r₀ x) ∧ ∀ x ∈ k.lists, n ≤ x → H.next ≤ (r x).addr

theorem keeps_term (e : Env) (r : REnv) (a : Term) : Keeps (a.run e r : HeapM V _) := by
  induction a with
  | lit m => exact keeps_pure _
  | var x => exact keeps_pure _
  | neg a ih => exact ih.bind fun _ => keeps_pure _
  | bin o a b iha ihb => exact iha.bind fun _ => ihb.bind fun _ => keeps_pure _
  | len xs => exact (keeps_read _).bind fun _ => keeps_pure _
  | item xs i ih =>
    refine ih.bind fun _ => (keeps_read _).bind fun _ => ?_
    split
    · exact keeps_pure _
    · exact keeps_throw _

theorem keeps_terms (e : Env) (r : REnv) (as : List Term) : Keeps (runs e r as : HeapM V _) := by
  induction as with
  | nil => exact keeps_pure _
  | cons a rest ih => exact (keeps_term e r a).bind fun _ => ih.bind fun _ => keeps_pure _

theorem keeps_source (e : Env) (r : REnv) (s : Source) : Keeps (s.run e r : HeapM V _) := by
  cases s with
  | range a => exact (keeps_term e r a).bind fun _ => keeps_pure _
  | items xs => exact keeps_read _

theorem keeps_test (e : Env) (r : REnv) (c : Test) : Keeps (c.run e r : HeapM V _) :=
  (keeps_term e r _).bind fun _ => (keeps_term e r _).bind fun _ => keeps_pure _

theorem keeps_room (e : Env) (r : REnv) (c : Test) : Keeps (c.roomRun e r : HeapM V _) :=
  (keeps_term e r _).bind fun _ => (keeps_term e r _).bind fun _ => keeps_pure _

/-- A step that keeps the heap, then the others. -/
theorem keeps_then {α β : Type} {P : Except PyException β × Heap V → Prop} {m : HeapM V α} (hm : Keeps m)
    {f : α → HeapM V β} (stop : ∀ x, P (.error x, K)) (go : ∀ a, P (runFrom (f a) K)) :
    P (runFrom (m >>= f) K) := by
  have h := hm K
  rcases e : runFrom m K with ⟨x | a, L⟩ <;> rw [e] at h <;> subst h
  · rw [runFrom_error e]; exact stop x
  · rw [runFrom_bind e]; exact go a

/-- A block that makes no list and appends to none leaves the heap as it was, however it ends. -/
theorem keeps_run (b : Block) (hp : b.pushes = []) (hw : b.news = false) {γ : Type} {ret : Int → HeapM V γ}
    (hr : ∀ v, Keeps (ret v)) (e : Env) (r : REnv) {next : Env → REnv → HeapM V γ} (hn : ∀ e r, Keeps (next e r)) :
    Keeps (b.run ret e r next) := by
  induction b generalizing γ e r with
  | done => exact hn e r
  | ret a => exact (keeps_term e r a).bind hr
  | set x a rest ih => exact (keeps_term e r a).bind fun _ => ih hp hw hr _ _ hn
  | new x as rest _ => simp [Block.news] at hw
  | push x a rest _ => simp [Block.pushes] at hp
  | ite c yes no rest iy ino ir =>
    simp only [Block.pushes, Block.news, List.append_eq_nil_iff, Bool.or_eq_false_iff] at hp hw
    refine (keeps_term e r _).bind fun _ => (keeps_term e r _).bind fun _ => ?_
    split
    · exact iy hp.1.1 hw.1.1 hr _ _ fun _ _ => ir hp.2 hw.2 hr _ _ hn
    · exact ino hp.1.2 hw.1.2 hr _ _ fun _ _ => ir hp.2 hw.2 hr _ _ hn
  | loop i src body rest ib ir =>
    simp only [Block.pushes, Block.news, List.append_eq_nil_iff, Bool.or_eq_false_iff] at hp hw
    have turns : ∀ js e r, Keeps (turnsRun (fun e r => body.run (fun _ => throw indexError) e r fun e r =>
        Pure.pure (e, r)) i js e r : HeapM V _) := by
      intro js
      induction js with
      | nil => exact fun _ _ => keeps_pure _
      | cons j js ij =>
        exact fun e r => (ib hp.1 hw.1 (fun _ => keeps_throw _) _ _ fun _ _ => keeps_pure _).bind fun _ => ij _ _
    exact (keeps_source e r src).bind fun _ => (turns _ _ _).bind fun _ => ir hp.2 hw.2 hr _ _ hn
  | «while» c body rest ib ir =>
    simp only [Block.pushes, Block.news, List.append_eq_nil_iff, Bool.or_eq_false_iff] at hp hw
    have turns : ∀ m e r, Keeps (whilesRun (fun e r => c.run e r) (fun e r => body.run (fun _ => throw indexError)
        e r fun e r => Pure.pure (e, r)) m e r : HeapM V _) := by
      intro m
      induction m with
      | zero =>
        intro e r
        refine (keeps_test e r c).bind fun b => ?_
        cases b <;> [exact keeps_pure _; exact keeps_throw _]
      | succ m im =>
        intro e r
        refine (keeps_test e r c).bind fun b => ?_
        cases b
        · exact keeps_pure _
        · exact (ib hp.1 hw.1 (fun _ => keeps_throw _) _ _ fun _ _ => keeps_pure _).bind fun _ => im _ _
    exact (keeps_room e r c).bind fun _ => (turns _ _ _).bind fun _ => ir hp.2 hw.2 hr _ _ hn

/-- What the turns of a loop leave. -/
def TurnsEnd (n : Nat) (w : List Nat) (r₀ : REnv) (H : Heap V) (k : Known) :
    Except PyException (Env × REnv) × Heap V → Prop
  | (.error _, K) => Framed n w r₀ H K
  | (.ok (_, r), K) => Framed n w r₀ H K ∧ Mine n r₀ H k r

/-- A block changes, on the cells of `H`, only those of the parameters of `w`, however it ends. -/
theorem run_framed {γ : Type} {w : List Nat} {r₀ : REnv} {ret : Int → HeapM V γ}
    {P : Except PyException γ × Heap V → Prop} (hf : ∀ x K, Framed n w r₀ H K → P (.error x, K))
    (hr : ∀ v K, Framed n w r₀ H K → P (runFrom (ret v) K)) (b : Block)
    {next : Env → REnv → HeapM V γ} (hk : Framed n w r₀ H K) (hm : Mine n r₀ H k r) (hw : b.pushes ⊆ w)
    (ok : b.ends n k ≠ .refused)
    (hn : ∀ after, b.ends n k = .goes after → ∀ K e r, Framed n w r₀ H K → Mine n r₀ H after r →
      P (runFrom (next e r) K)) :
    P (runFrom (b.run ret e r next) K) := by
  induction b generalizing γ K k e r next with
  | done => exact hn k rfl K e r hk hm
  | ret a => exact keeps_then (keeps_term e r a) (hf · K hk) fun v => hr v K hk
  | set x a rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    exact keeps_then (keeps_term e r a) (hf · K hk) fun v => ih hf hr (k := { k with ints := x :: k.ints }) hk hm hw ok hn
  | new x as rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine keeps_then (keeps_terms e r as) (hf · K hk) fun vs => ?_
    rw [runFrom_bind (show runFrom (alloc vs) K = (.ok ⟨K.next⟩, _) from rfl)]
    refine ih hf hr ⟨hk.1.trans (Nat.le_succ _), fun q hq ne => hk.2 q hq ?_⟩ ⟨fun y hy => ?_, fun y hy hn => ?_⟩ hw ok hn
    · simpa [Store.update, Nat.ne_of_lt (Nat.lt_of_lt_of_le hq hk.1)] using ne
    · simpa [REnv.set, Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hc.2)] using hm.1 y hy
    · by_cases hx : y = x
      · simpa [REnv.set, hx] using hk.1
      · simpa [REnv.set, hx] using hm.2 y ((List.mem_cons.mp hy).resolve_left hx) hn
  | push x a rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    simp only [Block.pushes, List.cons_subset] at hw
    refine keeps_then (keeps_term e r a) (hf · K hk) fun v => ?_
    simp only [modifyRef, bind_assoc]
    refine keeps_then (keeps_read _) (hf · K hk) fun c => ?_
    rw [runFrom_bind (show runFrom (writeRef (r x) (c ++ [v])) K = (.ok (), _) from rfl)]
    refine ih hf hr ⟨hk.1.trans (Nat.le_max_left _ _), fun q hq ne => ?_⟩ hm hw.2 ok hn
    by_cases hx : q = (r x).addr
    · by_cases hs : x < n
      · exact ⟨x, hw.1, hs, by rw [hx, hm.1 x hs]⟩
      · exact absurd hq (Nat.not_lt.mpr (hx ▸ hm.2 x (by simpa using hc.2) (Nat.le_of_not_lt hs)))
    · exact hk.2 q hq (by simpa [Store.update, hx] using ne)
  | ite c yes no rest iy ino ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Block.pushes, List.append_subset] at hw
    have follow : ∀ {side : Ends} {after : Known}, side = .goes after →
        (side = yes.ends n k ∨ side = no.ends n k) → ∀ K e r, Framed n w r₀ H K → Mine n r₀ H after r →
        P (runFrom (rest.run ret e r next) K) := by
      intro side after hs from_ K e r hk hm
      obtain ⟨mid, hj, -, hl⟩ := join_goes (fun e => ok (by rw [e])) hs from_
      simp only [hj] at ok hn
      exact ir hf hr hk ⟨hm.1, fun x hx => hm.2 x (hl hx)⟩ hw.2 ok hn
    have sides : yes.ends n k ≠ .refused ∧ no.ends n k ≠ .refused := by
      constructor <;> intro e <;> refine ok ?_
      · rw [e]; rfl
      · rw [e]; cases yes.ends n k <;> rfl
    refine keeps_then (keeps_term e r _) (hf · K hk) fun a => keeps_then (keeps_term e r _) (hf · K hk) fun b => ?_
    split
    · exact iy hf hr hk hm hw.1.1 sides.1 fun after ha => follow ha (.inl rfl)
    · exact ino hf hr hk hm hw.1.2 sides.2 fun after ha => follow ha (.inr rfl)
  | loop i src body rest ib ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Block.pushes, List.append_subset] at hw
    cases hb : body.ends n { k with ints := i :: k.ints } with
    | refused | returned => simp [hb] at ok
    | goes after =>
    simp only [hb] at ok hn
    refine keeps_then (keeps_source e r src) (hf · K hk) fun js => ?_
    -- The turns leave a framed heap, and lists as `k` says if they come to their end.
    have key : ∀ K e r, Framed n w r₀ H K → Mine n r₀ H k r →
        TurnsEnd n w r₀ H k (runFrom (turnsRun (fun e r =>
          body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) i js e r) K) := by
      clear hn ok hk hm hr hf
      induction js with
      | nil => exact fun K e r hk hm => ⟨hk, hm⟩
      | cons j js ij =>
        intro K e r hk hm
        have one := ib (P := TurnsEnd n w r₀ H k) (ret := fun _ => throw indexError)
          (next := fun e r => Pure.pure (e, r)) (fun _ _ h => h) (fun _ _ h => h) (e := e.set i j)
          (k := { k with ints := i :: k.ints }) hk hm hw.1
          (by simp [hb]) fun after' ha K e r hk hm => ⟨hk, hm.1, fun x hx => hm.2 x ((ends_mono body ha).2 hx)⟩
        simp only [turnsRun]
        revert one
        rcases ho : runFrom (body.run (fun _ => throw indexError) (e.set i j) r fun e r => Pure.pure (e, r)) K
          with ⟨x | ⟨u, v⟩, L⟩
        · rw [runFrom_error ho]; exact id
        · rw [runFrom_bind ho]; exact fun h => ij L u v h.1 h.2
    have key := key K e r hk hm
    revert key
    rcases ho : runFrom (turnsRun (fun e r => body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r))
      i js e r) K with ⟨x | ⟨u, v⟩, L⟩
    · rw [runFrom_error ho]; exact hf x L
    · rw [runFrom_bind ho]; exact fun h => ir hf hr h.1 h.2 hw.2 ok hn
  | «while» c body rest ib ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Block.pushes, List.append_subset] at hw
    cases hb : body.ends n k with
    | refused | returned => simp [hb] at ok
    | goes after =>
    simp only [hb] at ok hn
    refine keeps_then (keeps_room e r c) (hf · K hk) fun m => ?_
    have key : ∀ K e r, Framed n w r₀ H K → Mine n r₀ H k r →
        TurnsEnd n w r₀ H k (runFrom (whilesRun (fun e r => c.run e r) (fun e r =>
          body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) m e r) K) := by
      clear hn ok hk hm hr hf
      induction m with
      | zero =>
        intro K e r hk hm
        simp only [whilesRun]
        exact keeps_then (P := TurnsEnd n w r₀ H k) (keeps_test e r c) (fun _ => hk) fun
          | false => ⟨hk, hm⟩ | true => hk
      | succ m im =>
        intro K e r hk hm
        simp only [whilesRun]
        refine keeps_then (P := TurnsEnd n w r₀ H k) (keeps_test e r c) (fun _ => hk) fun
          | false => ⟨hk, hm⟩ | true => ?_
        have one := ib (P := TurnsEnd n w r₀ H k) (ret := fun _ => throw indexError)
          (next := fun e r => Pure.pure (e, r)) (fun _ _ h => h) (fun _ _ h => h) (e := e) (k := k) hk hm hw.1
          (by simp [hb]) fun after' ha K e r hk hm => ⟨hk, hm.1, fun x hx => hm.2 x ((ends_mono body ha).2 hx)⟩
        simp only [↓reduceIte]
        revert one
        rcases ho : runFrom (body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) K
          with ⟨x | ⟨u, v⟩, L⟩
        · rw [runFrom_error ho]; exact id
        · rw [runFrom_bind ho]; exact fun h => im L u v h.1 h.2
    have key := key K e r hk hm
    revert key
    rcases ho : runFrom (whilesRun (fun e r => c.run e r) (fun e r =>
      body.run (fun _ => throw indexError) e r fun e r => Pure.pure (e, r)) m e r) K with ⟨x | ⟨u, v⟩, L⟩
    · rw [runFrom_error ho]; exact hf x L
    · rw [runFrom_bind ho]; exact fun h => ir hf hr h.1 h.2 hw.2 ok hn

/-- Effects are complete: a cell of the caller that changes, even in a function that raises, is the one of
a parameter that the certificate says is written. -/
theorem writes_sound {fn : Prog} {c : Certificate} (h : fn.check c = true) {γ : Type} (ret : Int → HeapM V γ)
    (last : HeapM V γ) (hr : ∀ v, Keeps (ret v)) (hl : Keeps last) (args : List Arg) (H : Heap V) {q : Nat}
    (hq : q < H.next)
    (ne : (runFrom (fn.body.run ret (argInts args) (argRefs args) fun _ _ => last) H).2.store q ≠ H.store q) :
    ∃ x, Place.param x ∈ c.writes ∧ (argRefs args x).addr = q := by
  obtain ⟨hc, -, -, hw, -⟩ := check_spec h
  have ok : fn.body.ends fn.arity fn.known ≠ .refused := by
    simp only [Prog.closed, Bool.and_eq_true, Prog.ends] at hc
    split at hc <;> simp_all
  have small : ∀ x ∈ slots .ints fn.params, x < fn.arity := fun x hx => by
    simp [slots] at hx; exact hx.1
  have framed := run_framed (P := fun o => Framed fn.arity fn.body.pushes (argRefs args) H o.2) (ret := ret)
    (next := fun _ _ => last) (fun _ _ h => h) (fun v K hK => by rw [hr v K]; exact hK) fn.body
    (e := argInts args) ⟨Nat.le_refl _, fun _ _ h => absurd rfl h⟩
    ⟨fun _ _ => rfl, fun x hx hn => absurd (small x hx) (Nat.not_lt.mpr hn)⟩ (fun _ h => h) ok
    fun _ _ K _ _ hK _ => by rw [hl K]; exact hK
  obtain ⟨x, hx, hs, ha⟩ := framed.2 q hq ne
  exact ⟨x, by rw [hw]; simp [Prog.writes, hx, hs], ha⟩
end

/-! ## The emitted definition -/

theorem pyLen_eq (xs : List Int) : pyLen xs = (xs.length : Int) := rfl
theorem pyLen_array (xs : Array Int) : pyLen xs = (xs.toList.length : Int) := by simp [pyLen, PyLen.pyLen]
theorem pyArrayAppend_toList (xs : Array Int) (v : Int) : (pyArrayAppend xs v).toList = xs.toList ++ [v] := by
  simp [pyArrayAppend]
theorem pyIter_list (xs : List Int) : pyIter xs = xs := rfl
theorem pyIter_array (xs : Array Int) : pyIter xs = xs.toList := rfl

theorem pyGetItem_nth (xs : List Int) (k : Int) : pyGetItem xs k = nth xs k := by
  have out (s : String) : (pyPanic s : Int) = 0 := rfl
  change pyListGetItem xs k = _
  simp only [pyListGetItem, nth, Inside, out, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hk : k < 0 <;> simp only [hk, ↓reduceIte, false_or] <;> (split_ifs <;> try omega) <;> try rfl
  · rw [Int.add_comm]; cases xs[(k + xs.length).toNat]? <;> rfl

theorem pyGetItem_array (xs : Array Int) (k : Int) : pyGetItem xs k = nth xs.toList k := by
  rw [← pyGetItem_nth]; exact Twin.pyGetItem_array_twin xs.toList k

/-- A loop of the emitted program and one of the source keep `R` between their states, whatever the number of
turns; `R` may say how many are done, and the source meets no `IndexError`. -/
theorem loop_same {σ : Type} (R : Nat → σ → Env → LEnv → Prop) {items : List Int} {s : σ} {e : Env} {l : LEnv}
    {i : Nat} {step : Env → LEnv → Option (Env × LEnv)} {f : Int → σ → Id (ForInStep σ)} (start : R 0 s e l)
    (turn : ∀ (t : Nat) (j : Int), items[t]? = some j → ∀ s e l, R t s e l →
      ∃ s' e' l', f j s = .yield s' ∧ step (e.set i j) l = some (e', l') ∧ R (t + 1) s' e' l') :
    ∃ e' l', turns step i items e l = some (e', l') ∧ R items.length (forIn (m := Id) items s f) e' l' := by
  induction items generalizing R s e l with
  | nil => exact ⟨e, l, rfl, start⟩
  | cons j rest ih =>
    obtain ⟨s', e', l', hf, hs, h⟩ := turn 0 j rfl s e l start
    obtain ⟨u, v, ht, hR⟩ := ih (fun t => R (t + 1)) h fun t j hj => turn (t + 1) j (by simpa using hj)
    refine ⟨u, v, by simp only [turns, hs, ht], ?_⟩
    rw [List.forIn_cons, hf]
    exact hR

/-- The same for a `while`: each turn of the emitted loop is one of the source, and brings the test nearer to its
end. Where the loop stops the test no longer holds. -/
theorem while_same {σ : Type} (R : σ → Env → LEnv → Prop) {s : σ} {e : Env} {l : LEnv} (c : Test)
    {step : Env → LEnv → Option (Env × LEnv)} {f : Unit → σ → Id (ForInStep σ)} (start : R s e l)
    (turn : ∀ s e l, R s e l → (c.eval e l = some false ∧ f () s = .done s) ∨
      ∃ s' e' l', c.eval e l = some true ∧ step e l = some (e', l') ∧ f () s = .yield s' ∧
        c.room e' l' < c.room e l ∧ R s' e' l') :
    ∃ e' l', whiles (fun e l => c.eval e l) step (c.room e l) e l = some (e', l') ∧
      R (forIn (m := Id) Lean.Loop.mk s f) e' l' ∧ c.eval e' l' = some false := by
  suffices ∀ n s e l, c.room e l ≤ n → R s e l → ∃ e' l', whiles (fun e l => c.eval e l) step n e l = some (e', l') ∧
      R (forIn (m := Id) Lean.Loop.mk s f) e' l' ∧ c.eval e' l' = some false from this _ s e l (Nat.le_refl _) start
  intro n
  induction n with
  | zero =>
    intro s e l hn h
    have unroll := Lean.Loop.forIn_eq_of_monadTail (m := Id) (l := Lean.Loop.mk) (b := s) (f := f)
    rcases turn s e l h with ⟨ht, hf⟩ | ⟨s', e', l', -, -, -, hr, -⟩
    · rw [hf] at unroll
      refine ⟨e, l, by unfold whiles; simp only [ht], ?_, ht⟩
      change R (Lean.Loop.forIn Lean.Loop.mk s f) e l
      rw [unroll]; exact h
    · omega
  | succ n ih =>
    intro s e l hn h
    have unroll := Lean.Loop.forIn_eq_of_monadTail (m := Id) (l := Lean.Loop.mk) (b := s) (f := f)
    rcases turn s e l h with ⟨ht, hf⟩ | ⟨s', e', l', ht, hs, hf, hr, h'⟩
    · rw [hf] at unroll
      refine ⟨e, l, by unfold whiles; simp only [ht], ?_, ht⟩
      change R (Lean.Loop.forIn Lean.Loop.mk s f) e l
      rw [unroll]; exact h
    · rw [hf] at unroll
      obtain ⟨u, v, hw, hR, ht'⟩ := ih s' e' l' (by omega) h'
      refine ⟨u, v, by unfold whiles; simp only [ht, hs, hw], ?_, ht'⟩
      change R (Lean.Loop.forIn Lean.Loop.mk s f) u v
      rw [unroll]; exact hR

theorem counted_get {n : Int} {t : Nat} {j : Int} (h : (counted n)[t]? = some j) : j = t ∧ (t : Int) < n := by
  simp only [counted, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff] at h
  obtain ⟨a, ⟨ha, hb⟩, rfl⟩ := h
  simp at ha hb
  omega

theorem counted_length (n : Int) : (counted n).length = n.toNat := by simp [counted]
theorem get_lt {xs : List Int} {t : Nat} {j : Int} (h : xs[t]? = some j) : t < xs.length :=
  (List.getElem?_eq_some_iff.mp h).1
theorem pyRange_counted (n : Int) : pyRange n = counted n := pyRange_eq n

theorem allocM_eq {V α : Type} [Storable V α] (v : α) : (allocM v : HeapM V (Ref α)) = alloc v := rfl
/-- The emitted read of an item is the one of `Term.run`, with its `IndexError`. -/
theorem getItemM_eq {V : Type} [Storable V (List Int)] (r : Ref (List Int)) (k : Int) :
    (getItemM r k : HeapM V Int) = readRef r >>= fun c => if Inside c k then pure (nth c k) else throw (indexErrorAt k) := by
  change getItemRef r k = _
  simp only [getItemRef, readItemRef, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun c => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyIndexError?]
  by_cases h : Inside c k
  · simp only [Inside] at h; simp [h, Inside, pyGetItem_nth]
  · simp only [Inside] at h; simp only [h, Inside, ↓reduceIte]; rfl

theorem throw_bind {V α β : Type} (e : PyException) (f : α → HeapM V β) :
    (throw e : HeapM V α) >>= f = throw e := rfl

theorem ite_bind {V α β : Type} (c : Prop) [Decidable c] (a b : HeapM V α) (f : α → HeapM V β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by split <;> rfl

theorem LEnv.set_apply (l : LEnv) (x : Nat) (v : List Int) (y : Nat) : l.set x v y = if y = x then v else l y := rfl
theorem default_toList : (default : Array Int).toList = [] := rfl

/-- One normal form for the emitted `do` and for `Prog.value`, with the hypotheses on the loops. -/
macro "list_simp" at_:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Prog.value, Block.exec, Source.safe,
  Source.eval, Term.safe, Term.eval, AllSafe, evals, ints, lists, Inside, Rel.holds, Op.eval, Env.set_apply,
  LEnv.set_apply, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat,
  zero_ne_one, one_ne_zero, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, id, Id.run, bind, pure,
  dite_eq_ite, beq_iff_eq, bne_iff_ne, ne_eq, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int, pyLen_eq,
  pyLen_array, pyArrayAppend_toList, pyIter_list, pyIter_array, pyGetItem_nth, pyGetItem_array, pyRange_counted,
  counted_length, default_toList, Int.default_eq_zero, List.length_append, List.length_cons, List.length_nil,
  List.mem_cons, List.not_mem_nil, or_false, or_self, not_false_eq_true, not_true_eq_false, true_or, or_true,
  true_and, and_true, and_self, *] $[$at_]?)

/-- The same for one turn of a `while`, whose test is looked at. -/
macro "turn_simp" at_:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  (try simp only [Test.eval, Test.room, Rel.room] $[$at_]?) <;> (try list_simp $[$at_]?) <;>
  (try simp only [decide_true, decide_false, reduceCtorEq, Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true,
    false_and, and_false, false_or, or_false, true_and, exists_false, *] $[$at_]?))

/-- The same for a definition on the heap and `Prog.run` or `Prog.act`. -/
macro "heap_simp" : tactic => `(tactic| simp only [Prog.run, Prog.act, Block.run, Term.run, runs, argInts, argRefs,
  Rel.holds, Op.eval, Env.set_apply, REnv.set, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat,
  OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, ↓reduceIte, List.getElem?_cons_zero,
  List.getElem?_cons_succ, id, readRefM_eq, modifyRefM_eq, allocM_eq, getItemM_eq, throw_bind, pyLen_list, pyAppend_eq, dite_eq_ite, beq_iff_eq,
  bne_iff_ne, ne_eq, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int, bind_assoc, pure_bind, bind_pure,
  bind_pure_unit, ite_bind, *])

end PastaLean.Strict.Lists
