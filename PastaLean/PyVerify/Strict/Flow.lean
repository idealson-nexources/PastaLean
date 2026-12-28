import PastaLean.PyVerify.Strict.Rules

/-!
# Strict translation — integer functions with branches, locals and counted loops

Variables are slots: the parameters first, then the other names in the order in which the text binds them.
`Task.lean` proves, for the emitted definition `f`, `f x₀ … = Flow.value fn [x₀, …]`.
A loop is `for i in range(e):` with one fresh target; its length is any expression, evaluated once.
-/
set_option autoImplicit false

namespace PastaLean.Strict

inductive Arith | lit (n : Int) | var (x : Nat) | neg (a : Arith) | bin (o : Op) (a b : Arith)
  deriving Repr, DecidableEq, Inhabited

inductive Rel | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

structure Cond where
  rel : Rel
  left : Arith
  right : Arith
  deriving Repr, DecidableEq, Inhabited

/-- Statements in sequence: every constructor but `done` and `ret` carries what follows it. -/
inductive Block
  | done
  | ret (e : Arith)
  | set (x : Nat) (e : Arith) (next : Block)
  | ite (c : Cond) (yes no next : Block)
  | loop (i : Nat) (count : Arith) (body next : Block)
  deriving Repr, DecidableEq, Inhabited

structure Flow where
  arity : Nat
  body : Block
  deriving Repr, DecidableEq, Inhabited

/-! ## Meaning -/

abbrev Env := Nat → Int

def Env.of (args : List Int) : Env := fun x => args.getD x 0
def Env.set (e : Env) (x : Nat) (v : Int) : Env := fun y => if y = x then v else e y

def Arith.eval (e : Env) : Arith → Int
  | .lit n => n
  | .var x => e x
  | .neg a => -(a.eval e)
  | .bin o a b => o.eval (a.eval e) (b.eval e)

def Rel.holds : Rel → Int → Int → Prop
  | .lt, a, b => a < b | .le, a, b => a ≤ b | .gt, a, b => a > b | .ge, a, b => a ≥ b
  | .eq, a, b => a = b | .ne, a, b => a ≠ b

instance (r : Rel) (a b : Int) : Decidable (r.holds a b) := by
  cases r <;> simp only [Rel.holds] <;> infer_instance

def Cond.holds (c : Cond) (e : Env) : Prop := c.rel.holds (c.left.eval e) (c.right.eval e)

instance (c : Cond) (e : Env) : Decidable (c.holds e) := inferInstanceAs (Decidable (c.rel.holds _ _))

/-- `n` turns of a loop: the slot `i` is `0, 1, …`, the other slots go from one turn to the next. -/
def turns (step : Env → Env) (i : Nat) (n : Int) (e : Env) : Env :=
  (List.range n.toNat).foldl (fun e (j : Nat) => step (e.set i (j : Int))) e

/-- Runs a block: `ret` receives the returned value, `next` the slots at the end of the block. -/
def Block.exec {β : Type} (ret : Int → β) : Block → Env → (Env → β) → β
  | .done, e, next => next e
  | .ret a, e, _ => ret (a.eval e)
  | .set x a rest, e, next => rest.exec ret (e.set x (a.eval e)) next
  | .ite c yes no rest, e, next =>
    if c.holds e then yes.exec ret e fun e => rest.exec ret e next
    else no.exec ret e fun e => rest.exec ret e next
  | .loop i n body rest, e, next =>
    rest.exec ret (turns (fun e => body.exec (fun _ => e) e id) i (n.eval e) e) next

/-- The `0` is for a block that does not return: excluded by `Flow.check` (`flow_closed`). -/
def Flow.value (fn : Flow) (args : List Int) : Int := fn.body.exec id (Env.of args) fun _ => 0

/-! ## The check: no unbound name, no missing return, plain loops -/

def Arith.within (bound : List Nat) : Arith → Bool
  | .lit _ => true
  | .var x => bound.contains x
  | .neg a => a.within bound
  | .bin _ a b => a.within bound && b.within bound

def Cond.within (bound : List Nat) (c : Cond) : Bool := c.left.within bound && c.right.within bound

/-- Neither return, nor loop, nor assignment to the target. -/
def Block.plain (i : Nat) : Block → Bool
  | .done => true
  | .ret _ | .loop .. => false
  | .set x _ rest => x != i && rest.plain i
  | .ite _ a b rest => a.plain i && b.plain i && rest.plain i

/-- How a block ends: refused, or every path has returned, or it goes on with these slots bound. -/
inductive Ends | refused | returned | goes (bound : List Nat)
  deriving DecidableEq

/-- What a path knows after two branches: the names that both have bound. -/
def Ends.join : Ends → Ends → Ends
  | .refused, _ | _, .refused => .refused
  | .returned, r | r, .returned => r
  | .goes a, .goes b => .goes (a.filter b.contains)

def Block.ends : Block → List Nat → Ends
  | .done, bound => .goes bound
  | .ret a, bound => if a.within bound then .returned else .refused
  | .set x a rest, bound => if a.within bound then rest.ends (x :: bound) else .refused
  | .ite c yes no rest, bound =>
    if c.within bound then
      match (yes.ends bound).join (no.ends bound) with
      | .refused => .refused
      | .returned => if rest = .done then .returned else .refused
      | .goes bound => rest.ends bound
    else .refused
  | .loop i n body rest, bound =>
    if n.within bound && !bound.contains i && body.plain i then
      match body.ends (i :: bound) with
      | .goes _ => rest.ends bound
      | _ => .refused
    else .refused

def Block.loops : Block → Bool
  | .done | .ret _ => false
  | .set _ _ rest => rest.loops
  | .ite _ a b rest => a.loops || b.loops || rest.loops
  | .loop .. => true

def Flow.needs (fn : Flow) : List Fact :=
  (List.range fn.arity).map .exactInt ++ if fn.body.loops then [.builtinRange] else []

def Flow.check (fn : Flow) (c : Certificate) : Bool :=
  fn.body.ends (List.range fn.arity) = .returned && c.mode == .value && c.reads.isEmpty && c.writes.isEmpty
    && c.facts == fn.needs

/-! ## What the check gives -/

/-- The two states give the same value to the bound names. -/
def Same (bound : List Nat) (e e' : Env) : Prop := ∀ x ∈ bound, e x = e' x

theorem Same.set {bound : List Nat} {e e' : Env} (h : Same bound e e') (x : Nat) {v v' : Int} (hv : v = v') :
    Same (x :: bound) (e.set x v) (e'.set x v') := by
  intro y hy
  by_cases hx : y = x
  · simp [Env.set, hx, hv]
  · simpa [Env.set, hx] using h y ((List.mem_cons.mp hy).resolve_left hx)

theorem Arith.eval_same {bound : List Nat} {e e' : Env} (h : Same bound e e') {a : Arith}
    (ha : a.within bound = true) : a.eval e = a.eval e' := by
  induction a with
  | lit n => rfl
  | var x => exact h x (by simpa [Arith.within] using ha)
  | neg a ih => simp only [Arith.eval, ih ha]
  | bin o a b iha ihb =>
    simp only [Arith.within, Bool.and_eq_true] at ha
    simp only [Arith.eval, iha ha.1, ihb ha.2]

theorem Cond.holds_same {bound : List Nat} {e e' : Env} (h : Same bound e e') {c : Cond}
    (hc : c.within bound = true) : c.holds e ↔ c.holds e' := by
  simp only [Cond.within, Bool.and_eq_true] at hc
  simp only [Cond.holds, Arith.eval_same h hc.1, Arith.eval_same h hc.2]

theorem join_goes {a b : Ends} {after : List Nat} (h : a.join b = .goes after) :
    (a = .returned ∧ b = .goes after) ∨ (b = .returned ∧ a = .goes after) ∨
      ∃ x y, a = .goes x ∧ b = .goes y ∧ after = x.filter y.contains := by
  cases a <;> cases b <;> simp_all [Ends.join]

/-- What a branch has bound, if it goes on, covers what follows the two branches. -/
theorem join_covers {a b side : Ends} {after : List Nat} (h : a.join b ≠ .refused) (hs : side = .goes after)
    (from_ : side = a ∨ side = b) : ∃ mid, a.join b = .goes mid ∧ mid ⊆ after := by
  subst hs
  rcases from_ with rfl | rfl
  · cases b <;> simp_all [Ends.join]
  · cases a <;> simp_all [Ends.join]
    exact fun x hx => by simpa using (List.mem_filter.mp hx).2

theorem ends_mono (b : Block) {bound after : List Nat} (h : b.ends bound = .goes after) : bound ⊆ after := by
  induction b generalizing bound after with
  | done => simp only [Block.ends, Ends.goes.injEq] at h; subst h; exact fun _ hx => hx
  | ret a => simp only [Block.ends] at h; split at h <;> simp at h
  | set x a rest ih =>
    simp only [Block.ends] at h
    split at h
    · exact fun y hy => ih h (List.mem_cons_of_mem _ hy)
    · simp at h
  | ite c yes no rest iy ino ir =>
    simp only [Block.ends] at h
    split at h
    · split at h
      · simp at h
      · split at h <;> simp at h
      · next mid hj =>
        refine List.Subset.trans ?_ (ir h)
        rcases join_goes hj with ⟨_, hb⟩ | ⟨_, ha⟩ | ⟨x, y, ha, hb, rfl⟩
        · exact ino hb
        · exact iy ha
        · exact fun z hz => List.mem_filter.mpr ⟨iy ha hz, by simpa using ino hb hz⟩
    · simp at h
  | loop i n body rest _ ir =>
    simp only [Block.ends] at h
    split at h
    · split at h
      · exact ir h
      · simp at h
    · simp at h

/-- `exec` twice, from states that agree on the bound names: the two results are related as soon as the
two ways to return and the two continuations are, the latter on states that agree where `ends` says. -/
theorem exec_same {β : Type} {R : β → β → Prop} {ret ret' : Int → β} (hr : ∀ v, R (ret v) (ret' v))
    (b : Block) {bound : List Nat} {e e' : Env} (h : Same bound e e') {next next' : Env → β}
    (ok : b.ends bound ≠ .refused)
    (hn : ∀ after, b.ends bound = .goes after → ∀ e e', Same after e e' → R (next e) (next' e')) :
    R (b.exec ret e next) (b.exec ret' e' next') := by
  induction b generalizing β bound e e' next next' with
  | done => exact hn bound rfl e e' h
  | ret a =>
    simp only [Block.ends] at ok
    split at ok
    · next ha => simp only [Block.exec, Arith.eval_same h ha]; exact hr _
    · exact absurd rfl ok
  | set x a rest ih =>
    simp only [Block.ends] at ok hn
    split at ok
    · next ha =>
      simp only [ha, ↓reduceIte] at hn
      exact ih hr (h.set x (Arith.eval_same h ha)) ok hn
    · exact absurd rfl ok
  | ite c yes no rest iy ino ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    -- What follows the branches, from any state that a branch leaves.
    have follow : ∀ {side : Ends} {after : List Nat}, side = .goes after →
        (side = yes.ends bound ∨ side = no.ends bound) → ∀ u u', Same after u u' →
        R (rest.exec ret u next) (rest.exec ret' u' next') := by
      intro side after hs from_ u u' hu
      obtain ⟨mid, hj, hm⟩ := join_covers (fun e => ok (by rw [e])) hs from_
      simp only [hj] at ok hn
      exact ir hr (fun x hx => hu x (hm hx)) ok hn
    have sides : yes.ends bound ≠ .refused ∧ no.ends bound ≠ .refused := by
      constructor <;> intro e <;> refine ok ?_
      · rw [e]; rfl
      · rw [e]; cases yes.ends bound <;> rfl
    simp only [Block.exec, Cond.holds_same h hc]
    split
    · exact iy hr h sides.1 fun after ha => follow ha (.inl rfl)
    · exact ino hr h sides.2 fun after ha => follow ha (.inr rfl)
  | loop i n body rest ib ir =>
    simp only [Block.ends] at ok hn
    split at ok
    on_goal 2 => exact absurd rfl ok
    next hc =>
    simp only [hc, ↓reduceIte] at hn
    simp only [Bool.and_eq_true] at hc
    cases hb : body.ends (i :: bound) with
    | refused | returned => simp [hb] at ok
    | goes after =>
    simp only [hb] at ok hn
    refine ir hr ?_ ok hn
    simp only [Arith.eval_same h hc.1.1, turns]
    generalize List.range (n.eval e').toNat = l
    clear hn ok
    induction l generalizing e e' with
    | nil => exact h
    | cons j l il =>
      refine il ?_
      have hs : Same (i :: bound) (e.set i j) (e'.set i j) := h.set i rfl
      exact ib (R := Same bound) (fun _ x hx => hs x (List.mem_cons_of_mem _ hx)) hs (by simp [hb])
        fun after' ha u u' hu x hx => hu x (ends_mono body ha (List.mem_cons_of_mem _ hx))

/-- An accepted function returns on every path and reads no unbound name: its value depends neither on
what the slots held before, nor on the `0` of `Flow.value`. -/
theorem flow_closed {fn : Flow} {c : Certificate} (h : fn.check c = true) {e e' : Env}
    (same : ∀ x < fn.arity, e x = e' x) (other other' : Env → Int) :
    fn.body.exec id e other = fn.body.exec id e' other' := by
  simp only [Flow.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hend := h.1.1.1.1
  exact exec_same (R := Eq) (fun _ => rfl) fn.body (bound := List.range fn.arity)
    (fun x hx => same x (List.mem_range.mp hx)) (by simp [hend]) (by simp [hend])

/-! ## The emitted definition -/

theorem pyRange_eq (n : Int) : pyRange n = (List.range n.toNat).map fun (j : Nat) => (j : Int) := by
  simp [pyRange, List.range_eq_range', List.map_eq_flatMap]

/-- A loop of the emitted program and one of the source keep `R` between their states, whatever the
number of turns. -/
theorem loop_same {σ : Type} (R : σ → Env → Prop) {n : Int} {s : σ} {e : Env} {i : Nat} {step : Env → Env}
    {f : Int → σ → Id (ForInStep σ)} (start : R s e)
    (turn : ∀ (j : Int) (s : σ) (e : Env), R s e →
      match f j s with | .yield s => R s (step (e.set i j)) | .done _ => False) :
    R (forIn (m := Id) (pyRange n) s f) (turns step i n e) := by
  rw [pyRange_eq]
  unfold turns
  induction List.range n.toNat generalizing s e with
  | nil => exact start
  | cons j l ih =>
    have h := turn j s e start
    simp only [List.map_cons, List.forIn_cons, List.foldl_cons]
    cases hf : f j s with
    | yield t => rw [hf] at h; exact ih h
    | done t => rw [hf] at h; exact h.elim

/-- What no turn touches. -/
theorem turns_keep {step : Env → Env} {i : Nat} (L : List Nat) (turn : ∀ (j : Int) (e : Env), ∀ k ∉ L, step (e.set i j) k = e k)
    (n : Int) (e : Env) : ∀ k ∉ L, turns step i n e k = e k := by
  unfold turns
  induction List.range n.toNat generalizing e with
  | nil => exact fun _ _ => rfl
  | cons j l ih => exact fun k hk => (ih _ k hk).trans (turn j e k hk)

theorem Env.set_apply (e : Env) (x : Nat) (v : Int) (y : Nat) : e.set x v y = if y = x then v else e y := rfl
theorem Env.of_apply (args : List Int) (x : Nat) : Env.of args x = (args[x]?).getD 0 := by
  simp [Env.of, List.getD_eq_getElem?_getD]

/-- One normal form for the emitted `do` and for `Flow.value`, with the hypotheses on the loops. -/
macro "flow_simp" : tactic => `(tactic| simp only [Flow.value, Block.exec, Cond.holds, Rel.holds, Arith.eval,
  Op.eval, Env.set_apply, Env.of_apply, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one,
  OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
  Option.getD_some, id, Id.run, bind, pure, dite_eq_ite, beq_iff_eq, bne_iff_ne, ne_eq, pyAdd_int, pySub_int, pyMul_int,
  Int.default_eq_zero, List.mem_cons, List.not_mem_nil, or_false, or_self, not_false_eq_true, not_true_eq_false,
  true_or, or_true, *])

end PastaLean.Strict
