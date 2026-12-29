import PastaLean.PyAPI.Split
import PastaLean.PyVerify.Strict.Lists

/-!
# Strict translation — one function, parts of it left to an interpreter

A function is a sequence of operations of three kinds:
* *pure*: the call of a function of the same module that `Lists.Prog.check` accepts in value mode;
* *state*: an operation on lists and dicts whose law is known when the objects are exactly that;
* *interpreted*: anything that may run other Python code, here the read of an attribute.

`Runtime` is what the split function asks of the interpreter that it runs in, a parameter. `Host` is any
interpreter: a state of its own, and for each operation outside of the known laws any function of that state,
the shared cells included, which may raise. `Prog.python` is what Python does with the function in a host,
`Prog.split` what the split function does. `split_sound`: the same end, value or exception, in the same state.
Nothing is asked of the objects or of the code of the module: `region` looks before each pure part, and leaves
the call to the interpreter when it is not what was translated.
-/
set_option autoImplicit false

namespace PastaLean.Strict.Splits

open PastaLean.Split

def _root_.PastaLean.Split.Given.plain : Given → Plain | .int n => .int n | .ints xs => .ints xs.toList

def _root_.PastaLean.Split.Kind.ty : Kind → Ty | .int => .int | .ints => .ints

def _root_.PastaLean.Split.Op.eval : PastaLean.Split.Op → Int → Int → Int
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b

def _root_.PastaLean.Split.Rel.holds : PastaLean.Split.Rel → Int → Int → Bool
  | .lt, a, b => a < b | .le, a, b => a ≤ b | .gt, a, b => a > b | .ge, a, b => a ≥ b
  | .eq, a, b => a = b | .ne, a, b => a ≠ b

/-! ## The function -/

inductive Atom | var (x : Nat) | lit (n : Int)
  deriving Repr, DecidableEq, Inhabited

mutual
/-- In the order in which Python evaluates. -/
inductive Exp
  | atom (a : Atom) | call (f : Nat) (args : Args) | attr (e : Exp) (name : String)
  | item (e : Exp) (k : String) | len (e : Exp) | bin (o : PastaLean.Split.Op) (a b : Exp) | same (a b : Exp)
  deriving Repr, DecidableEq, Inhabited
inductive Args | nil | cons (a : Exp) (rest : Args)
  deriving Repr, DecidableEq, Inhabited
end

inductive Test | rel (r : PastaLean.Split.Rel) (a b : Exp) | same (a b : Exp) | not (t : Test)
  deriving Repr, DecidableEq, Inhabited

/-- `append` takes an atom: Python looks `append` up before it evaluates the argument. -/
inductive Block
  | done | ret (e : Exp) | pair (a b : Exp)
  | set (x : Nat) (e : Exp) (next : Block) | act (e : Exp) (next : Block)
  | append (e : Exp) (a : Atom) (next : Block) | ite (c : Test) (yes no next : Block)
  deriving Repr, DecidableEq, Inhabited

/-- A pure function: its name, the builtins that it reads, and what it is. -/
structure Callee where
  name : String
  uses : List String
  kinds : List Kind
  fn : Lists.Prog
  deriving Repr, DecidableEq, Inhabited

structure Prog where
  arity : Nat
  callees : List Callee
  body : Block
  deriving Repr, DecidableEq, Inhabited

section
variable {m : Type → Type} [Monad m] {V : Type}

/-- An unbound variable is excluded by `Prog.closed`. -/
abbrev Slots (V : Type) := Nat → V

def Slots.set (s : Slots V) (x : Nat) (v : V) : Slots V := fun y => if y = x then v else s y

def Atom.get (rt : Runtime m V) (s : Slots V) : Atom → V | .var x => s x | .lit n => rt.int n

-- `names`: the pure functions; `callee`: what a call of one of them does, with the object that its name gave.
variable (rt : Runtime m V) (names : List String) (callee : Nat → V → List V → m V)

mutual
/-- The name of a function is looked up before its arguments are evaluated, and what it gave then is called. -/
def Exp.run (s : Slots V) : Exp → m V
  | .atom a => pure (a.get rt s)
  | .call f args => do
    let g ← rt.load (names[f]?.getD "")
    callee f g (← args.run s)
  | .attr e name => do rt.attr (← e.run s) name
  | .item e k => do rt.item (← e.run s) k
  | .len e => do
    let g ← rt.load "len"
    rt.call g [← e.run s]
  | .bin o a b => do rt.bin o (← a.run s) (← b.run s)
  | .same a b => do return rt.bool (← rt.same (← a.run s) (← b.run s))
def Args.run (s : Slots V) : Args → m (List V)
  | .nil => pure []
  | .cons a rest => do
    let v ← a.run s
    return v :: (← rest.run s)
end

def Test.run (s : Slots V) : Test → m Bool
  | .rel r a b => do rt.rel r (← a.run rt names callee s) (← b.run rt names callee s)
  | .same a b => do rt.same (← a.run rt names callee s) (← b.run rt names callee s)
  | .not t => do return !(← t.run s)

/-- `fr`: the frame, that holds the locals. -/
def Block.run (fr : V) : Block → Slots V → (Slots V → m V) → m V
  | .done, s, next => next s
  | .ret e, s, _ => e.run rt names callee s
  | .pair a b, s, _ => do return rt.pair (← a.run rt names callee s) (← b.run rt names callee s)
  | .set x e rest, s, next => do
    let v ← e.run rt names callee s
    rt.put fr x v
    rest.run fr (s.set x v) next
  | .act e rest, s, next => do
    let _ ← e.run rt names callee s
    rest.run fr s next
  | .append e a rest, s, next => do
    rt.append (← e.run rt names callee s) (a.get rt s)
    rest.run fr s next
  | .ite c yes no rest, s, next => do
    if ← c.run rt names callee s then yes.run fr s fun s => rest.run fr s next
    else no.run fr s fun s => rest.run fr s next

def Prog.run (p : Prog) (args : List V) : m V :=
  rt.frame args fun fr =>
    p.body.run rt (p.callees.map (·.name)) callee fr (fun x => args[x]?.getD rt.unit) fun _ => pure rt.unit

/-- The split function; `codes` are the pure regions, in the order of `p.callees`. -/
def Prog.split (p : Prog) (codes : List (List Given → Int)) (args : List V) : m V := do
  if ← rt.quiet then
    p.run rt (fun k f args => match p.callees[k]? with
      | some c => rt.region f c.name c.uses c.kinds (codes[k]?.getD fun _ => 0) args
      | none => pure rt.unit) args
  else rt.whole args
end

/-! ## Any interpreter -/

inductive Value
  | int (n : Int) | bool (b : Bool) | none | pair (a b : Value) | list (r : Nat) | dict (r : Nat) | other (o : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- An exact list, or a dict whose keys are exact texts. An object of another kind is a matter of the host. -/
inductive Cell | list (xs : List Value) | dict (items : List (String × Value))
  deriving Repr, Inhabited

def Value.int? : Value → Option Int | .int n => some n | _ => Option.none

theorem ints_back (xs : List Int) : (xs.map Value.int).mapM Value.int? = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Value.int?]

/-- A list of integers is a list that holds nothing else. -/
instance : Storable Cell (List Int) where
  inject xs := .list (xs.map .int)
  project | .list xs => xs.mapM Value.int? | .dict _ => Option.none
  project_inject := ints_back

/-- No cell holds a list of lists here: `Lists` asks for the instance and never uses it. -/
instance : Storable Cell (List (Ref (List Int))) := rowsAsInts

/-- The cells that both sides share, and all that the interpreter holds besides: other objects, the globals, what
the code that it ran has counted. -/
structure World (S : Type) where
  heap : Heap Cell
  rest : S

abbrev M (X S : Type) := EStateM X (World S)

/-- What the known laws do not say, on exceptions `X`, is any function of the world: it may change the shared
cells, bind a name again, begin to trace, raise. `frame` and `put` may too: they let objects go. -/
structure Host (X S : Type) where
  raised : PyException → X
  quiet : World S → Bool
  load : String → M X S Value
  kept : String → Value → World S → Bool
  still : String → World S → Bool
  frame : List Value → (Value → M X S Value) → M X S Value
  put : Value → Nat → Value → M X S Unit
  whole : List Value → M X S Value
  call : Value → List Value → M X S Value
  attr : Value → String → M X S Value
  item : Value → String → M X S Value
  append : Value → Value → M X S Unit
  same : Value → Value → World S → Bool
  bin : PastaLean.Split.Op → Value → Value → M X S Value
  rel : PastaLean.Split.Rel → Value → Value → M X S Bool

section
variable {X S : Type}

def cell? (w : World S) : Value → Option Cell | .list r | .dict r => w.heap.store r | _ => Option.none

/-- The operations in a host. The laws of Python that are used are here, and only here: `len`, `append` and `is`
on an exact list (`len` when the object that is called is the builtin), `d["k"]` on a dict with texts for keys that
has this one, `+`, `-`, `*` and comparisons on exact integers. Everything else is the host's, a missing key included. -/
def Host.runtime (h : Host X S) : Runtime (M X S) Value where
  int := .int
  bool := .bool
  pair := .pair
  unit := .none
  quiet := do return h.quiet (← get)
  load := h.load
  kept n f := do return h.kept n f (← get)
  still n := do return h.still n (← get)
  given
    | .int n => return some (.int n)
    | .list r => do match cell? (← get) (.list r) with
      | some (.list xs) => return (xs.mapM Value.int?).map (.ints ·.toArray)
      | _ => return Option.none
    | _ => return Option.none
  frame := h.frame
  put := h.put
  whole := h.whole
  call f args := do
    let w ← get
    if h.kept "len" f w then
      match args with
      | [v] => match v, cell? w v with
        | .list _, some (.list xs) => return .int xs.length
        | .dict _, some (.dict items) => return .int items.length
        | _, _ => h.call f args
      | _ => h.call f args
    else h.call f args
  attr := h.attr
  item v k := do
    match v, cell? (← get) v with
    | .dict _, some (.dict items) => match items.lookup k with | some x => return x | Option.none => h.item v k
    | _, _ => h.item v k
  append v x := do
    let w ← get
    match v, cell? w v with
    | .list r, some (.list xs) =>
      set { w with heap := ⟨w.heap.store.update r (.list (xs ++ [x])), max w.heap.next (r + 1), wf_write w.heap r _⟩ }
    | _, _ => h.append v x
  same a b := do
    match a, b with
    | .list r, .list q | .dict r, .dict q => return r == q
    | _, _ => return h.same a b (← get)
  bin o a b := match a, b with | .int m, .int n => return .int (o.eval m n) | _, _ => h.bin o a b
  rel r a b := match a, b with | .int m, .int n => return r.holds m n | _, _ => h.rel r a b

def Value.arg : Value → Arg | .int n => .int n | .list r => .ints ⟨r⟩ | _ => .int 0

/-- A program on the cells alone, in the world. -/
def Host.ran (h : Host X S) (p : HeapM Cell Int) : M X S Value := fun w =>
  match runFrom p w.heap with
  | (.ok n, K) => .ok (.int n) { w with heap := K }
  | (.error x, K) => .error (h.raised x) { w with heap := K }

/-- What Python does at `f(args)`, for the object `f`. While nobody traces, `f` is the function of the module and the
names that it reads are what they were, its text runs, on the cells; for other arguments than those of its annotations,
or when something has changed, the host says what happens. -/
def Host.calls (h : Host X S) (c : Callee) (f : Value) (args : List Value) : M X S Value := do
  if ← h.runtime.quiet then
    if ← h.runtime.kept c.name f then
      if ← h.runtime.stills c.uses then
        match ← h.runtime.givens c.kinds args with
        | some _ => h.ran (c.fn.run (args.map Value.arg))
        | none => h.runtime.call f args
      else h.runtime.call f args
    else h.runtime.call f args
  else h.runtime.call f args

/-- What Python does with the function while nobody traces when it starts. -/
def Prog.python (p : Prog) (h : Host X S) (args : List Value) : M X S Value :=
  p.run h.runtime (fun k f args => match p.callees[k]? with
    | some c => h.calls c f args
    | none => pure .none) args

/-- The hypothesis on the interpreter: where nobody traces, it runs the function as `Prog.python` says. -/
def Host.Faithful (h : Host X S) (p : Prog) : Prop :=
  ∀ args w, h.quiet w = true → (h.whole args).run w = (p.python h args).run w

/-- `code` is the function on the contents, and no index of it is outside. -/
def Right (fn : Lists.Prog) (code : List Given → Int) : Prop :=
  ∀ gs : List Given, List.Forall₂ Plain.fits (gs.map Given.plain) fn.params →
    fn.value (gs.map Given.plain) = .ok (code gs)

/-- A function that may be a pure region: it writes nothing and makes no list. -/
def Callee.pure (c : Callee) : Bool :=
  c.fn.params == c.kinds.map (·.ty) && c.fn.check ⟨.value, c.fn.needs, c.fn.reads, c.fn.writes⟩
    && c.fn.body.pushes.isEmpty && !c.fn.body.news && c.uses == (if c.fn.body.terms.any (·.lens) then ["len"] else []) ++
      (if c.fn.body.loops true then ["range"] else [])

/-- `P` of all lists of arguments of the given kinds, one variable for each. -/
def All : List Kind → (List Given → Prop) → Prop
  | [], P => P []
  | .int :: ks, P => ∀ n, All ks fun gs => P (.int n :: gs)
  | .ints :: ks, P => ∀ xs, All ks fun gs => P (.ints xs :: gs)

theorem All.get {ks : List Kind} {P : List Given → Prop} (h : All ks P) {gs : List Given}
    (f : List.Forall₂ Plain.fits (gs.map Given.plain) (ks.map (·.ty))) : P gs := by
  induction ks generalizing P gs with
  | nil => cases gs <;> simp at f; exact h
  | cons k ks ih =>
    cases gs with
    | nil => simp at f
    | cons g gs =>
      simp only [List.map_cons, List.forall₂_cons] at f
      cases k <;> cases g <;> first
        | exact (f.1 : False).elim
        | exact ih (h _) f.2

theorem right_of {fn : Lists.Prog} {code : List Given → Int} (ks : List Kind) (e : fn.params = ks.map (·.ty))
    (h : All ks fun gs => fn.value (gs.map Given.plain) = .ok (code gs)) : Right fn code :=
  fun _ f => h.get (e ▸ f)

/-! ### The proof -/

theorem run_bind {α β : Type} (p : M X S α) (f : α → M X S β) (w : World S) :
    (p >>= f).run w = match p.run w with | .ok a w => (f a).run w | .error x w => .error x w := by
  change EStateM.bind p f w = _
  unfold EStateM.bind
  simp only [EStateM.run]
  cases p w <;> rfl

/-- What the host gives for an argument is what the cells show; the world stays. -/
theorem given_run (h : Host X S) (v : Value) (w : World S) :
    ∃ g, (h.runtime.given v).run w = .ok g w ∧ ∀ g', g = some g' → Shows w.heap v.arg g'.plain := by
  cases v with
  | int n => exact ⟨_, rfl, fun g' e => by cases e; exact .int n⟩
  | list r =>
    have e : (h.runtime.given (.list r)).run w = .ok (match cell? w (.list r) with
        | some (.list xs) => (xs.mapM Value.int?).map fun ns => Given.ints ns.toArray | _ => none) w := by
      change EStateM.run (match cell? w (.list r) with | some (.list xs) => _ | _ => _) w = _
      split <;> rfl
    rw [e]
    rcases hc : cell? w (.list r) with _ | (xs | ds)
    · exact ⟨_, rfl, fun _ e => by cases e⟩
    · refine ⟨_, rfl, fun g' e => ?_⟩
      rcases hx : xs.mapM Value.int? with _ | ns
      · simp [hx] at e
      simp only [hx, Option.map, Option.some.injEq] at e
      subst e
      exact .ints ⟨_, hc, hx⟩
    · exact ⟨_, rfl, fun _ e => by cases e⟩
  | _ => exact ⟨_, rfl, fun _ e => by cases e⟩

theorem givens_run (h : Host X S) (ts : List Kind) (vs : List Value) (w : World S) :
      ∃ g, (h.runtime.givens ts vs).run w = .ok g w ∧ ∀ gs, g = some gs →
      List.Forall₂ (Shows w.heap) (vs.map Value.arg) (gs.map Given.plain) ∧
        List.Forall₂ Plain.fits (gs.map Given.plain) (ts.map (·.ty)) := by
  induction ts generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨_, rfl, fun _ e => by cases e; exact ⟨.nil, .nil⟩⟩
    | cons => exact ⟨_, rfl, fun _ e => by cases e⟩
  | cons t ts ih =>
    cases vs with
    | nil => exact ⟨_, rfl, fun _ e => by cases e⟩
    | cons v vs =>
      obtain ⟨g, hg, sg⟩ := given_run h v w
      obtain ⟨gs, hgs, sgs⟩ := ih vs
      simp only [Runtime.givens]
      rw [run_bind, hg]
      cases g with
      | none => exact ⟨_, rfl, fun _ e => by cases e⟩
      | some g =>
        simp only
        split
        · next hf =>
          rw [run_bind, hgs]
          refine ⟨_, rfl, fun all e => ?_⟩
          cases gs with
          | none => cases e
          | some gs =>
            cases e
            refine ⟨.cons (sg g rfl) (sgs gs rfl).1, .cons ?_ (sgs gs rfl).2⟩
            cases t <;> cases g <;> simp [Given.fits] at hf <;> trivial
        · exact ⟨_, rfl, fun _ e => by cases e⟩

/-- A pure region is the call: the same integer, and the cells as they were. -/
theorem region_sound (h : Host X S) {c : Callee} (hc : c.pure = true) {code : List Given → Int}
    (right : Right c.fn code) (f : Value) (args : List Value) :
    h.runtime.region f c.name c.uses c.kinds code args = h.calls c f args := by
  simp only [Callee.pure, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨types, check⟩, pushes⟩, news⟩, -⟩ := hc
  unfold Runtime.region Host.calls
  refine congrArg (Bind.bind _) (funext fun q => ?_)
  split <;> [skip; rfl]
  refine congrArg (Bind.bind _) (funext fun q => ?_)
  split <;> [skip; rfl]
  refine congrArg (Bind.bind _) (funext fun q => ?_)
  split <;> [skip; rfl]
  funext w
  change EStateM.run (_ >>= _) w = EStateM.run (_ >>= _) w
  obtain ⟨g, hg, sg⟩ := givens_run h c.kinds args w
  rw [run_bind, run_bind, hg]
  cases g with
  | none => rfl
  | some gs =>
    obtain ⟨shows_, fits⟩ := sg gs rfl
    rw [← types] at fits
    obtain ⟨K, hK, -⟩ := Lists.value_sound check rfl shows_ fits
    have keeps := Lists.keeps_run (V := Cell) c.fn.body pushes news (ret := Pure.pure) (fun _ => keeps_pure _)
      (Lists.argInts (args.map Value.arg)) (Lists.argRefs (args.map Value.arg))
      (next := fun _ _ => throw Lists.noReturn) (fun _ _ => keeps_throw _) w.heap
    change (runFrom (c.fn.run (args.map Value.arg)) w.heap).2 = w.heap at keeps
    rw [hK] at keeps
    rw [right gs fits] at hK
    simp only at keeps
    subst keeps
    change _ = h.ran (c.fn.run (args.map Value.arg)) w
    simp only [Host.ran, hK]
    rfl

/-- The split function is the function: for every host, whatever its code does to the shared cells, to the names
or to who traces, and whether it raises. The end is the same value or the same exception, in the same world: what was
written before an exception is there, and nothing that comes after it has run. -/
theorem split_sound (p : Prog) (h : Host X S) (faithful : h.Faithful p) (codes : List (List Given → Int))
    (pures : List.Forall₂ (fun c code => c.pure = true ∧ Right c.fn code) p.callees codes)
    (args : List Value) :
    p.split h.runtime codes args = h.whole args := by
  funext w
  change EStateM.run (_ >>= _) w = _
  rw [run_bind]
  change EStateM.run (if h.quiet w = true then _ else _) w = _
  split
  · next q =>
    change _ = (h.whole args).run w
    rw [faithful args w q]
    refine congrArg (fun c => EStateM.run (p.run h.runtime c args) w) 
      (funext fun k => funext fun f => funext fun args => ?_)
    rcases hk : p.callees[k]? with _ | c
    · rfl
    · obtain ⟨code, hc, hp, right⟩ : ∃ code, codes[k]? = some code ∧ c.pure = true ∧ Right c.fn code := by
        clear faithful
        revert pures k
        generalize p.callees = cs
        intro pures
        induction pures with
        | nil => intro k hk; simp at hk
        | cons one _ ih =>
          intro k hk
          cases k with
          | zero => cases hk; exact ⟨_, rfl, one⟩
          | succ k => exact ih k hk
      simp only [hc, Option.getD_some]
      exact region_sound h hp right f args
  · rfl

section
variable (h : Host X S) (whole : List Value → M X S Value) (names : List String)
  (callee : Nat → Value → List Value → M X S Value) (s : Slots Value)

mutual
theorem Exp.run_whole : (e : Exp) →
    e.run ({ h with whole } : Host X S).runtime names callee s = e.run h.runtime names callee s
  | .atom _ => rfl
  | .call _ args => by simp only [Exp.run, Args.run_whole args]; rfl
  | .attr e _ | .item e _ | .len e => by simp only [Exp.run, Exp.run_whole e]; rfl
  | .bin _ a b | .same a b => by simp only [Exp.run, Exp.run_whole a, Exp.run_whole b]; rfl
theorem Args.run_whole : (as : Args) →
    as.run ({ h with whole } : Host X S).runtime names callee s = as.run h.runtime names callee s
  | .nil => rfl
  | .cons a rest => by simp only [Args.run, Exp.run_whole a, Args.run_whole rest]
end

theorem Test.run_whole (t : Test) :
    t.run ({ h with whole } : Host X S).runtime names callee s = t.run h.runtime names callee s := by
  induction t <;> simp only [Test.run, Exp.run_whole, *] <;> rfl
end

theorem Block.run_whole (h : Host X S) (whole : List Value → M X S Value) (names : List String)
    (callee : Nat → Value → List Value → M X S Value)
    (fr : Value) (b : Block) (s : Slots Value) (next : Slots Value → M X S Value) :
    b.run ({ h with whole } : Host X S).runtime names callee fr s next = b.run h.runtime names callee fr s next := by
  induction b generalizing s next <;> simp only [Block.run, Exp.run_whole, Test.run_whole, *] <;> rfl

theorem calls_whole (h : Host X S) (whole : List Value → M X S Value) (c : Callee) (f : Value)
    (args : List Value) : ({ h with whole } : Host X S).calls c f args = h.calls c f args := by
  have stills : ∀ ns, ({ h with whole } : Host X S).runtime.stills ns = h.runtime.stills ns := fun ns => by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [Runtime.stills, ih]; rfl
  have givens : ∀ ks vs, ({ h with whole } : Host X S).runtime.givens ks vs = h.runtime.givens ks vs := fun ks => by
    induction ks with
    | nil => intro vs; cases vs <;> rfl
    | cons k ks ih => intro vs; cases vs <;> [rfl; (simp only [Runtime.givens, ih]; rfl)]
  simp only [Host.calls, stills, givens]
  rfl

/-- `Faithful` can be met, whatever the rest of the host does: by the interpreter that does what `Prog.python` says. -/
theorem faithful_met (p : Prog) (h : Host X S) : ({ h with whole := p.python h } : Host X S).Faithful p := by
  intro args w _
  refine congrArg (EStateM.run · w) ?_
  simp only [Prog.python, Prog.run, calls_whole]
  exact congrArg (h.frame args) (funext fun fr => (Block.run_whole h _ _ _ fr p.body _ _).symm)

/-- An operation that raises ends the function: `next` does not run. -/
theorem stops (rt : Runtime (M X S) Value) (names : List String) (callee : Nat → Value → List Value → M X S Value)
    (fr : Value) (e : Exp) (x : Nat)
    (rest : Block) (s : Slots Value) (next : Slots Value → M X S Value) {w w' : World S} {err : X}
    (h : (e.run rt names callee s).run w = .error err w') :
    ((Block.set x e rest).run rt names callee fr s next).run w = .error err w' := by
  simp only [Block.run]
  rw [run_bind, h]

end

/-! ## The emitted definition -/

theorem pyLen_toList (xs : Array Int) : pyLen xs = pyLen xs.toList := by simp [pyLen, PyLen.pyLen]
theorem pyGetItem_toList (xs : Array Int) (k : Int) : (pyGetItem xs k : Int) = pyGetItem xs.toList k := by
  rw [Lists.pyGetItem_array, Lists.pyGetItem_nth]
theorem pyIter_toList (xs : Array Int) : pyIter xs = pyIter xs.toList := rfl

/-- `Prog.split` in the shape of the emitted `do`. -/
macro "split_simp" : tactic => `(tactic| simp only [Prog.split, Prog.run, Block.run, Exp.run, Args.run,
  Test.run, Atom.get,
  Slots.set, List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
  Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one,
  one_ne_zero, ↓reduceIte, bind_assoc, pure_bind, Kind.ty])

end PastaLean.Strict.Splits
