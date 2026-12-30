import PastaLean.PyAPI.SplitOwn
import PastaLean.PyVerify.Strict.Lists

/-!
# Strict translation — one function, parts of it left to an interpreter

A function is a sequence of operations of three kinds:
* *pure*: the call of a function of the same module that `Lists.Prog.check` accepts in value mode;
* *writes*: the call of such a function that appends to its one list, with no loop and no index (`Callee.writer`);
* *state*: an operation on lists and dicts whose law is known when the objects are exactly that;
* *interpreted*: anything that may run other Python code, the read of an attribute, `d[k]`, a method.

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

/-- What the expression is, for its parts. -/
def _root_.PastaLean.Split.Calc.eval (ns : Nat → Int) : Calc → Int
  | .leaf i => ns i | .lit n => n | .bin o a b => o.eval (a.eval ns) (b.eval ns)

/-- The parts are numbered from `lo`, each once, in the order in which they are evaluated: the number after the last. -/
def _root_.PastaLean.Split.Calc.after (lo : Nat) : Calc → Option Nat
  | .leaf i => if i = lo then some (lo + 1) else none
  | .lit _ => some lo
  | .bin _ a b => match a.after lo with | some k => b.after k | none => none

/-! ## The function -/

inductive Atom | var (x : Nat) | lit (n : Int)
  deriving Repr, DecidableEq, Inhabited

mutual
/-- In the order in which Python evaluates. -/
inductive Exp
  | atom (a : Atom) | call (f : Nat) (args : Args) | attr (e : Exp) (name : String)
  | item (e : Exp) (k : String) | len (e : Exp)
  /-- The call of a function or a class of the module that is not translated, or of a builtin. -/
  | free (name : String) (args : Args)
  /-- An expression on integers, the name of the region, and its parts. -/
  | arith (name : String) (t : Calc) (parts : Args)
  | get (e k : Exp) | meth (e : Exp) (name : String) (args : Args) | bin (o : PastaLean.Split.Op) (a b : Exp) | same (a b : Exp)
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
-- `calc`: what is done of an expression on integers.
variable (rt : Runtime m V) (names : List String) (callee : Nat → V → List V → m V) (calc_ : String → Calc → List (m V) → m V)

mutual
/-- The name of a function is looked up before its arguments are evaluated, and what it gave then is called. -/
def Exp.run (s : Slots V) : Exp → m V
  | .atom a => pure (a.get rt s)
  | .call f args => do
    let g ← rt.load (names[f]?.getD "")
    callee f g (← args.run s)
  | .free name args => do
    let g ← rt.load name
    rt.call g (← args.run s)
  | .arith name t parts => calc_ name t (parts.each s)
  | .attr e name => do rt.attr (← e.run s) name
  | .item e k => do rt.item (← e.run s) k
  | .len e => do
    let g ← rt.load "len"
    rt.call g [← e.run s]
  | .get e k => do rt.get (← e.run s) (← k.run s)
  | .meth e name args => do
    let g ← rt.attr (← e.run s) name
    rt.call g (← args.run s)
  | .bin o a b => do rt.bin o (← a.run s) (← b.run s)
  | .same a b => do return rt.bool (← rt.same (← a.run s) (← b.run s))
def Args.run (s : Slots V) : Args → m (List V)
  | .nil => pure []
  | .cons a rest => do
    let v ← a.run s
    return v :: (← rest.run s)
/-- Each part, not run yet. -/
def Args.each (s : Slots V) : Args → List (m V)
  | .nil => []
  | .cons a rest => a.run s :: rest.each s
end

def Test.run (s : Slots V) : Test → m Bool
  | .rel r a b => do rt.rel r (← a.run rt names callee calc_ s) (← b.run rt names callee calc_ s)
  | .same a b => do rt.same (← a.run rt names callee calc_ s) (← b.run rt names callee calc_ s)
  | .not t => do return !(← t.run s)

/-- `fr`: the frame, that holds the locals. -/
def Block.run (fr : V) : Block → Slots V → (Slots V → m V) → m V
  | .done, s, next => next s
  | .ret e, s, _ => e.run rt names callee calc_ s
  | .pair a b, s, _ => do return rt.pair (← a.run rt names callee calc_ s) (← b.run rt names callee calc_ s)
  | .set x e rest, s, next => do
    let v ← e.run rt names callee calc_ s
    rt.put fr x v
    rest.run fr (s.set x v) next
  | .act e rest, s, next => do
    let _ ← e.run rt names callee calc_ s
    rest.run fr s next
  | .append e a rest, s, next => do
    rt.append (← e.run rt names callee calc_ s) (a.get rt s)
    rest.run fr s next
  | .ite c yes no rest, s, next => do
    if ← c.run rt names callee calc_ s then yes.run fr s fun s => rest.run fr s next
    else no.run fr s fun s => rest.run fr s next

def Prog.run (p : Prog) (args : List V) : m V :=
  rt.frame args fun fr =>
    p.body.run rt (p.callees.map (·.name)) callee calc_ fr (fun x => args[x]?.getD rt.unit) fun _ => pure rt.unit

/-- The emitted term of a function of the module: one that writes nothing, or one that appends. -/
inductive Code | pure (code : List Given → Int) | writes (code : List Given → Int × List Int)

/-- The split function; `codes` are the translated regions, in the order of `p.callees`. -/
def Prog.split (p : Prog) (codes : List Code) (args : List V) : m V := do
  if ← rt.quiet then
    p.run rt (fun k f args => match p.callees[k]?, codes[k]? with
      | some c, some (.pure code) => rt.region f c.name c.uses c.kinds code args
      | some c, some (.writes code) => rt.writes f c.name c.uses c.kinds code args
      | _, _ => pure rt.unit)
      (fun name t parts => if t.after 0 = some parts.length then rt.arith name t (fun ns => t.eval ns) [] parts else t.plain rt parts) args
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
  pick : Value → Value → M X S Value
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
  get := h.pick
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
  note _ _ := return ()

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
    | none => pure .none) (fun _ t parts => t.plain h.runtime parts) args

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

def _root_.PastaLean.Strict.Lists.Term.plain : Lists.Term → Bool
  | .lit _ | .var _ | .len _ => true
  | .neg a => a.plain
  | .bin _ a b => a.plain && b.plain
  | .item .. => false

/-- Terms without an index, no loop, no list made: such a block raises nothing. -/
def _root_.PastaLean.Strict.Lists.Block.straight : Lists.Block → Bool
  | .done => true
  | .ret a => a.plain
  | .set _ a rest | .push _ a rest => a.plain && rest.straight
  | .ite c yes no rest => c.left.plain && c.right.plain && yes.straight && no.straight && rest.straight
  | .new .. | .loop .. | .while .. => false

/-- Every path ends by a `return`. -/
def _root_.PastaLean.Strict.Lists.Block.sure : Lists.Block → Bool
  | .ret _ => true
  | .set _ _ rest | .push _ _ rest => rest.sure
  | .ite _ yes no rest => (yes.sure && no.sure) || rest.sure
  | _ => false

/-- The lists that a block names: with one list in the parameters, and none made, there is one. -/
def _root_.PastaLean.Strict.Lists.Term.names (x : Nat) : Lists.Term → Bool
  | .lit _ | .var _ => true
  | .neg a => a.names x
  | .bin _ a b => a.names x && b.names x
  | .len y => y == x
  | .item y k => y == x && k.names x

def _root_.PastaLean.Strict.Lists.Block.names (x : Nat) : Lists.Block → Bool
  | .done => true
  | .ret a => a.names x
  | .set _ a rest => a.names x && rest.names x
  | .push y a rest => y == x && a.names x && rest.names x
  | .ite c yes no rest => c.left.names x && c.right.names x && yes.names x && no.names x && rest.names x
  | .new .. | .loop .. | .while .. => false

/-- A function that may be a region that writes: it appends to its one list, and raises nothing. -/
def Callee.writer (c : Callee) : Bool :=
  c.fn.params == c.kinds.map (·.ty) && c.fn.check ⟨.heap, c.fn.needs, c.fn.reads, c.fn.writes⟩
    && !c.fn.body.pushes.isEmpty && !c.fn.unit && c.kinds.count .ints == 1
    && c.fn.body.straight && c.fn.body.sure && c.fn.body.names (c.kinds.idxOf .ints)
    && c.uses == (if c.fn.body.terms.any (·.lens) then ["len"] else [])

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
    obtain ⟨o, K, hK, -, ended⟩ := Lists.value_sound check rfl shows_ fits
    rw [right gs fits] at ended
    obtain rfl := ended.ok
    have keeps := Lists.keeps_run (V := Cell) c.fn.body pushes news (ret := Pure.pure) (fun _ => keeps_pure _)
      (Lists.argInts (args.map Value.arg)) (Lists.argRefs (args.map Value.arg))
      (next := fun _ _ => throw Lists.noReturn) (fun _ _ => keeps_throw _) w.heap
    change (runFrom (c.fn.run (args.map Value.arg)) w.heap).2 = w.heap at keeps
    rw [hK] at keeps
    simp only at keeps
    subst keeps
    change _ = h.ran (c.fn.run (args.map Value.arg)) w
    simp only [Host.ran, hK]
    rfl

/-! ### A region that appends -/

section
variable {V : Type} [Storable V (List Int)]

/-- One more item, as `append` writes it. -/
def grow (r : Ref (List Int)) (H : Heap V) (n : Int) : Heap V := (runFrom (modifyRef r (· ++ [n])) H).2

theorem grow_run {r : Ref (List Int)} {xs : List Int} {H : Heap V} (h : Strict.Cell H r xs) (n : Int) :
    runFrom (modifyRef r (· ++ [n])) H = (.ok (), grow r H n) ∧ Strict.Cell (grow r H n) r (xs ++ [n]) := by
  unfold grow
  simp only [modifyRef]
  rw [runFrom_bind (read_cell h)]
  refine ⟨rfl, Storable.inject (xs ++ [n]), ?_, Storable.project_inject _⟩
  exact ite_eq_left rfl

theorem cell_grows {r : Ref (List Int)} {xs : List Int} {H : Heap V} (h : Strict.Cell H r xs) (ys : List Int) :
    Strict.Cell (ys.foldl (grow r) H) r (xs ++ ys) := by
  induction ys generalizing xs H with
  | nil => simpa using h
  | cons y ys ih => simpa using ih (grow_run h y).2

/-- The block on the content `xs ++ ys` of the one list, where `ys` is what was appended. -/
def follow {β : Type} (xs : List Int) (ret : Int → List Int → β) :
    Lists.Block → Env → List Int → (Env → List Int → β) → β
  | .ret a, e, ys, _ => ret (a.eval e fun _ => xs ++ ys) ys
  | .set x a rest, e, ys, next => follow xs ret rest (e.set x (a.eval e fun _ => xs ++ ys)) ys next
  | .push _ a rest, e, ys, next => follow xs ret rest e (ys ++ [a.eval e fun _ => xs ++ ys]) next
  | .ite c yes no rest, e, ys, next =>
    if c.rel.holds (c.left.eval e fun _ => xs ++ ys) (c.right.eval e fun _ => xs ++ ys)
    then follow xs ret yes e ys fun e ys => follow xs ret rest e ys next
    else follow xs ret no e ys fun e ys => follow xs ret rest e ys next
  | _, e, ys, next => next e ys

theorem follow_map {β γ : Type} (f : β → γ) (xs : List Int) (ret : Int → List Int → β) (b : Lists.Block) (e : Env)
    (ys : List Int) (next : Env → List Int → β) :
    f (follow xs ret b e ys next) = follow xs (fun n ys => f (ret n ys)) b e ys fun e ys => f (next e ys) := by
  induction b generalizing e ys next <;> simp only [follow]
  case set ih | push ih => exact ih _ _ _
  case ite iy ino ir => split <;> simp only [iy, ino, ir]

theorem follow_sure {β : Type} (xs : List Int) (ret : Int → List Int → β) (b : Lists.Block) (h : b.sure = true) (e : Env)
    (ys : List Int) (next next' : Env → List Int → β) : follow xs ret b e ys next = follow xs ret b e ys next' := by
  induction b generalizing e ys next next' with
  | ret => rfl
  | set _ _ _ ih | push _ _ _ ih => exact ih h _ _ _ _
  | ite c yes no rest iy ino ir =>
    simp only [Lists.Block.sure, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [follow]
    rcases h with ⟨hy, hn⟩ | h
    · rw [iy hy, ino hn]
    · simp only [ir h _ _ next next']
  | _ => simp [Lists.Block.sure] at h

theorem term_over {r : Ref (List Int)} {x : Nat} {xs : List Int} {H : Heap V} (h : Strict.Cell H r xs) (e : Env)
    {rs : Lists.REnv} (hr : rs x = r) (a : Lists.Term) (hp : a.plain = true) (hn : a.names x = true) :
    runFrom (a.run e rs) H = (.ok (a.eval e fun _ => xs), H) := by
  induction a with
  | lit | var => rfl
  | neg a ih => simp only [Lists.Term.run]; rw [runFrom_bind (ih hp hn)]; rfl
  | bin o a b ia ib =>
    simp only [Lists.Term.plain, Lists.Term.names, Bool.and_eq_true] at hp hn
    simp only [Lists.Term.run]
    rw [runFrom_bind (ia hp.1 hn.1), runFrom_bind (ib hp.2 hn.2)]; rfl
  | len y =>
    simp only [Lists.Term.names, beq_iff_eq] at hn
    subst hn hr
    simp only [Lists.Term.run]
    rw [runFrom_bind (read_cell h)]; rfl
  | item => simp [Lists.Term.plain] at hp

theorem block_over {γ : Type} {r : Ref (List Int)} {x : Nat} {xs : List Int} {H : Heap V} (h : Strict.Cell H r xs)
    {rs : Lists.REnv} (hr : rs x = r) (ret : Int → HeapM V γ) (b : Lists.Block) (hs : b.straight = true)
    (hn : b.names x = true) (e : Env) (ys : List Int) (next : Env → Lists.REnv → HeapM V γ) :
    runFrom (b.run ret e rs next) (ys.foldl (grow r) H) =
      follow xs (fun n ys => runFrom (ret n) (ys.foldl (grow r) H)) b e ys
        fun e ys => runFrom (next e rs) (ys.foldl (grow r) H) := by
  induction b generalizing e ys next with
  | done => rfl
  | ret a => simp only [Lists.Block.run, follow]; rw [runFrom_bind (term_over (cell_grows h ys) e hr a hs hn)]
  | set y a rest ih =>
    simp only [Lists.Block.straight, Lists.Block.names, Bool.and_eq_true] at hs hn
    simp only [Lists.Block.run, follow]
    rw [runFrom_bind (term_over (cell_grows h ys) e hr a hs.1 hn.1)]
    exact ih hs.2 hn.2 _ _ _
  | push y a rest ih =>
    simp only [Lists.Block.straight, Lists.Block.names, Bool.and_eq_true, beq_iff_eq] at hs hn
    obtain ⟨⟨rfl, ha⟩, hn⟩ := hn
    simp only [Lists.Block.run, follow]
    rw [runFrom_bind (term_over (cell_grows h ys) e hr a hs.1 ha), hr,
      runFrom_bind (grow_run (cell_grows h ys) _).1, ← ih hs.2 hn, List.foldl_append]
    rfl
  | ite c yes no rest iy ino ir =>
    simp only [Lists.Block.straight, Lists.Block.names, Bool.and_eq_true] at hs hn
    simp only [Lists.Block.run, follow]
    rw [runFrom_bind (term_over (cell_grows h ys) e hr _ hs.1.1.1.1 hn.1.1.1.1),
      runFrom_bind (term_over (cell_grows h ys) e hr _ hs.1.1.1.2 hn.1.1.1.2)]
    split
    · rw [iy hs.1.1.2 hn.1.1.2]; simp only [ir hs.2 hn.2]
    · rw [ino hs.1.2 hn.1.2]; simp only [ir hs.2 hn.2]
  | _ => simp [Lists.Block.straight] at hs

/-- What such a function gives for the content `xs`, whatever the heap: its result, and what it appends. -/
def gives (fn : Lists.Prog) (e : Env) (xs : List Int) : Int × List Int :=
  follow xs Prod.mk fn.body e [] fun _ ys => (0, ys)

theorem run_gives {fn : Lists.Prog} {x : Nat} {xs : List Int} {H : Heap V} {args : List Arg}
    (h : Strict.Cell H (Lists.argRefs args x) xs) (hs : fn.body.straight = true) (sure : fn.body.sure = true)
    (hn : fn.body.names x = true) :
    runFrom (fn.run args) H = (.ok (gives fn (Lists.argInts args) xs).1,
      (gives fn (Lists.argInts args) xs).2.foldl (grow (Lists.argRefs args x)) H) := by
  have b := block_over h (rs := Lists.argRefs args) rfl (γ := Int) Pure.pure fn.body hs hn (Lists.argInts args) []
    fun _ _ => throw Lists.noReturn
  refine b.trans ?_
  rw [gives, follow_map fun p : Int × List Int =>
    ((.ok p.1, p.2.foldl (grow (Lists.argRefs args x)) H) : Except PyException Int × Heap V)]
  exact follow_sure _ _ _ sure _ _ _ _
end

/-- The arguments, the list being at `r`. -/
def _root_.PastaLean.Split.Given.arg (r : Ref (List Int)) : Given → Arg | .int n => .int n | .ints _ => .ints r

/-- `code` is the function with its list alone on a heap. -/
def Writes (c : Callee) (code : List Given → Int × List Int) : Prop :=
  All c.kinds fun gs => ∃ xs, target c.kinds gs = some (.ints xs) ∧
    code gs = appended (fun r => c.fn.run (gs.map (Given.arg r))) xs

theorem no_list {h : Heap Cell} (r : Ref (List Int)) {ks : List Kind} (none : ks.count .ints = 0) {vs : List Value}
    {gs : List Given} (sh : List.Forall₂ (Shows h) (vs.map Value.arg) (gs.map Given.plain))
    (fits : List.Forall₂ Plain.fits (gs.map Given.plain) (ks.map (·.ty))) :
    gs.map (Given.arg r) = vs.map Value.arg := by
  induction ks generalizing vs gs with
  | nil => cases gs <;> cases vs <;> simp_all
  | cons k ks ih =>
    cases gs <;> cases vs <;> simp only [List.map_cons, List.map_nil, List.forall₂_cons, List.forall₂_nil_left_iff,
      List.forall₂_nil_right_iff, reduceCtorEq] at sh fits
    next g gs v vs =>
    cases k with
    | ints => simp at none
    | int =>
      cases g with
      | ints => exact (fits.1 : False).elim
      | int n =>
        rw [List.map_cons, List.map_cons, ih (by simpa using none) sh.2 fits.2]
        generalize v.arg = a at sh
        obtain ⟨⟨⟩, -⟩ := sh
        rfl

/-- Where the one list is, among the kinds, the values and what is given for them. -/
theorem target_at {h : Heap Cell} {ks : List Kind} (one : ks.count .ints = 1) {vs : List Value} {gs : List Given}
    (sh : List.Forall₂ (Shows h) (vs.map Value.arg) (gs.map Given.plain))
    (fits : List.Forall₂ Plain.fits (gs.map Given.plain) (ks.map (·.ty))) :
    ∃ r xs, target ks vs = some (.list r) ∧ target ks gs = some (.ints xs) ∧ Strict.Cell h ⟨r⟩ xs.toList ∧
      gs.map (Given.arg ⟨r⟩) = vs.map Value.arg ∧
      ∀ q, Lists.argRefs (gs.map (Given.arg q)) (ks.idxOf .ints) = q := by
  induction ks generalizing vs gs with
  | nil => simp at one
  | cons k ks ih =>
    cases gs <;> cases vs <;> simp only [List.map_cons, List.map_nil, List.forall₂_cons, List.forall₂_nil_left_iff,
      List.forall₂_nil_right_iff, reduceCtorEq] at sh fits
    next g gs v vs =>
    cases k with
    | int =>
      obtain ⟨r, xs, hv, hg, hc, ha, hq⟩ := ih (by simpa using one) sh.2 fits.2
      cases g with
      | ints => exact (fits.1 : False).elim
      | int n =>
        refine ⟨r, xs, hv, hg, hc, ?_, fun q => ?_⟩
        · rw [List.map_cons, List.map_cons, ha]
          generalize v.arg = a at sh
          obtain ⟨⟨⟩, -⟩ := sh
          rfl
        · rw [List.idxOf_cons_ne _ (by decide)]
          exact hq q
    | ints =>
      cases g with
      | int => exact (fits.1 : False).elim
      | ints xs =>
        cases v with
        | list r =>
          have tail := no_list ⟨r⟩ (by simpa using one) sh.2 fits.2
          obtain ⟨hs, -⟩ := sh
          cases hs with
          | ints hc => exact ⟨r, xs, rfl, rfl, hc, by rw [List.map_cons, List.map_cons, tail]; rfl, fun q => by
              rw [List.idxOf_cons_self]; rfl⟩
        | _ => exact absurd sh.1 (by simp only [Value.arg, Given.plain]; intro h; cases h)

theorem ints_only {vs : List Value} {xs : List Int} (h : vs.mapM Value.int? = some xs) : vs = xs.map .int := by
  induction vs generalizing xs with
  | nil => simp at h; subst h; rfl
  | cons v vs ih =>
    rw [List.mapM_cons] at h
    cases v with
    | int n =>
      rcases hy : vs.mapM Value.int? with _ | ys
      · rw [hy] at h; cases h
      · rw [hy] at h; cases h; rw [ih hy]; rfl
    | _ => cases h

/-- `append` of the interpreter, on a list of integers, is the one of the cells. -/
theorem extend_run (h : Host X S) {r : Nat} (ys : List Int) {xs : List Int} (w : World S)
    (hc : Strict.Cell w.heap (⟨r⟩ : Ref (List Int)) xs) :
    (h.runtime.extend (.list r) ys).run w = .ok () { w with heap := ys.foldl (grow ⟨r⟩) w.heap } := by
  induction ys generalizing w xs with
  | nil => rfl
  | cons y ys ih =>
    have one : (h.runtime.append (.list r) (.int y)).run w = .ok () { w with heap := grow ⟨r⟩ w.heap y } := by
      obtain ⟨c, hs, hp⟩ := hc
      cases c with
      | dict => simp [Storable.project] at hp
      | list vs =>
        have hv := ints_only hp
        subst hv
        have hg : grow (⟨r⟩ : Ref (List Int)) w.heap y =
            ⟨w.heap.store.update r (.list (xs.map .int ++ [.int y])), max w.heap.next (r + 1), wf_write w.heap r _⟩ := by
          unfold grow
          simp only [modifyRef]
          rw [runFrom_bind (read_cell ⟨_, hs, hp⟩)]
          simp [writeRef, runFrom, HeapM.run, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.run,
            Storable.inject]
        rw [hg]
        change EStateM.run (match Value.list r, cell? w (.list r) with
          | .list r, some (.list xs) => _ | _, _ => _) w = _
        rw [show cell? w (.list r) = some (.list (xs.map .int)) from hs]
        rfl
    simp only [Runtime.extend]
    rw [run_bind, show h.runtime.int y = Value.int y from rfl, one]
    exact ih _ (grow_run hc y).2

theorem own_cell (xs : List Int) : Strict.Cell (ownHeap xs) (⟨0⟩ : Ref (List Int)) xs := ⟨⟨xs⟩, rfl, rfl⟩

/-- A region that writes is the call: the same integer, and the same items at the end of the list. -/
theorem writes_sound (h : Host X S) {c : Callee} (hc : c.writer = true) {code : List Given → Int × List Int}
    (right : Writes c code) (f : Value) (args : List Value) :
    h.runtime.writes f c.name c.uses c.kinds code args = h.calls c f args := by
  simp only [Callee.writer, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨-, one⟩, straight⟩, sure⟩, names⟩, -⟩ := hc
  unfold Runtime.writes Host.calls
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
    obtain ⟨sh, fits⟩ := sg gs rfl
    obtain ⟨r, xs, hv, ht, hcell, ha, hq⟩ := target_at one sh fits
    obtain ⟨ys, hy, hcode⟩ := All.get right fits
    cases ht.symm.trans hy
    have away := run_gives (V := Own) (fn := c.fn) (args := gs.map (Given.arg ⟨0⟩)) (by rw [hq]; exact own_cell xs.toList)
      straight sure names
    have here := run_gives (V := Cell) (fn := c.fn) (args := gs.map (Given.arg ⟨r⟩)) (by rw [hq]; exact hcell)
      straight sure names
    have same : Lists.argInts (gs.map (Given.arg ⟨0⟩)) = Lists.argInts (gs.map (Given.arg ⟨r⟩)) := by
      funext x
      simp only [Lists.argInts, List.getElem?_map]
      rcases gs[x]? with _ | (_ | _) <;> rfl
    rw [hq] at away here
    have out : code gs = gives c.fn (Lists.argInts (gs.map (Given.arg ⟨r⟩))) xs.toList := by
      obtain ⟨v, hs, hp⟩ := cell_grows (V := Own) (own_cell xs.toList)
        (gives c.fn (Lists.argInts (gs.map (Given.arg ⟨0⟩))) xs.toList).2
      obtain ⟨zs⟩ := v
      cases hp
      rw [hcode, appended, away]
      change (_, ((Heap.store _ 0).map _).getD []) = _
      rw [show Heap.store _ 0 = _ from hs, ← same]
      simp
    simp only [hv, out]
    rw [run_bind, extend_run h _ w hcell]
    rw [← ha]
    change _ = h.ran (c.fn.run (gs.map (Given.arg ⟨r⟩))) w
    simp only [Host.ran, here]
    rfl

/-! ### An expression on integers -/

section
variable (h : Host X S)

/-- Parts that are known. -/
def known (ns : List Int) : List (M X S Value) := ns.map fun n => pure (.int n)

theorem _root_.PastaLean.Split.Calc.plain_known (t : Calc) {lo hi : Nat} (at_ : t.after lo = some hi) (ns : List Int) (rest : List (M X S Value))
    (le : hi ≤ ns.length) :
    lo ≤ hi ∧ t.plain h.runtime (known ns ++ rest) = pure (.int (t.eval fun i => ns[i]?.getD 0)) := by
  induction t generalizing lo hi with
  | leaf i =>
    simp only [Calc.after] at at_
    split at at_ <;> [skip; cases at_]
    cases at_
    have lt : i < ns.length := by omega
    refine ⟨by omega, ?_⟩
    simp [Calc.plain, Calc.eval, known, List.getElem?_append_left, lt]
  | lit n => cases at_; exact ⟨Nat.le_refl _, rfl⟩
  | bin o a b ia ib =>
    simp only [Calc.after] at at_
    split at at_ <;> [skip; cases at_]
    next k ha =>
    have hb := ib at_ le
    have ha := ia ha (Nat.le_trans hb.1 le)
    refine ⟨Nat.le_trans ha.1 hb.1, ?_⟩
    simp only [Calc.plain, ha.2, hb.2, pure_bind]
    rfl

theorem _root_.PastaLean.Split.Calc.plain_same (t : Calc) {lo hi : Nat} (at_ : t.after lo = some hi) {ls ks : List (M X S Value)}
    (same : ∀ i, lo ≤ i → ls[i]? = ks[i]?) : lo ≤ hi ∧ t.plain h.runtime ls = t.plain h.runtime ks := by
  induction t generalizing lo hi with
  | leaf i =>
    simp only [Calc.after] at at_
    split at at_ <;> [skip; cases at_]
    next e => cases at_; exact ⟨by omega, by simp only [Calc.plain, same i (by omega)]⟩
  | lit n => cases at_; exact ⟨Nat.le_refl _, rfl⟩
  | bin o a b ia ib =>
    simp only [Calc.after] at at_
    split at at_ <;> [skip; cases at_]
    next k ha =>
    have ha := ia ha same
    have hb := ib at_ fun i q => same i (Nat.le_trans ha.1 q)
    exact ⟨Nat.le_trans ha.1 hb.1, by simp only [Calc.plain, ha.2, hb.2]⟩

/-- The first part that is not known may be run before the expression: what stands before it is arithmetic on integers. -/
theorem _root_.PastaLean.Split.Calc.plain_first (t : Calc) {lo hi : Nat} (at_ : t.after lo = some hi) (ns : List Int) (part : M X S Value)
    (rest : List (M X S Value)) (le : lo ≤ ns.length) (lt : ns.length < hi) :
    t.plain h.runtime (known ns ++ part :: rest) =
      part >>= fun v => t.plain h.runtime (known ns ++ pure v :: rest) := by
  have there (p : M X S Value) : (known ns ++ p :: rest)[ns.length]? = some p := by simp [known]
  induction t generalizing lo hi with
  | leaf i =>
    simp only [Calc.after] at at_
    split at at_ <;> [skip; cases at_]
    cases at_
    obtain rfl : i = ns.length := by omega
    simp only [Calc.plain, there, Option.getD_some, bind_pure]
  | lit n => cases at_; omega
  | bin o a b ia ib =>
    simp only [Calc.after] at at_
    split at at_ <;> [skip; cases at_]
    next k ha =>
    simp only [Calc.plain]
    by_cases q : ns.length < k
    · rw [ia ha le q]
      simp only [bind_assoc]
      refine congrArg (Bind.bind _) (funext fun v => congrArg (Bind.bind _) (funext fun x => ?_))
      have := (b.plain_same h at_ (ls := known ns ++ part :: rest) (ks := known ns ++ pure v :: rest) fun i hi => by
        rw [List.getElem?_append_right (by simp [known]; omega), List.getElem?_append_right (by simp [known]; omega)]
        obtain ⟨j, hj⟩ : ∃ j, i - (known (X := X) (S := S) ns).length = j + 1 := ⟨i - ns.length - 1, by simp [known]; omega⟩
        simp only [hj, List.getElem?_cons_succ]).2
      rw [this]
    · have ka (p) := (a.plain_known h ha ns (p :: rest) (by omega)).2
      simp only [ka, pure_bind]
      rw [ib at_ (by omega) lt]
      simp only [bind_assoc]

theorem arith_go (name : String) (t : Calc) (rest : List (M X S Value)) (ns : List Int) (at_ : t.after 0 = some (ns.length + rest.length)) :
    h.runtime.arith name t (fun ns => t.eval ns) ns rest = t.plain h.runtime (known ns ++ rest) := by
  induction rest generalizing ns with
  | nil =>
    rw [(t.plain_known h at_ ns [] (by simp)).2]
    rfl
  | cons part rest ih =>
    rw [t.plain_first h at_ ns part rest (Nat.zero_le _) (by simp)]
    simp only [Runtime.arith]
    refine congrArg (Bind.bind _) (funext fun v => ?_)
    have other (B : M X S Value) (A : Int → M X S Value) (g : ∀ n, v ≠ .int n) :
        (h.runtime.given v >>= fun g => match g with | some (.int n) => A n | _ => B) = B := by
      cases v with
      | int n => exact (g n rfl).elim
      | list r =>
        funext w
        change EStateM.run (_ >>= _) w = _
        obtain ⟨g', hg, sg⟩ := given_run h (.list r) w
        rw [run_bind, hg]
        rcases g' with _ | (n | xs)
        · rfl
        · cases sg _ rfl
        · rfl
      | _ => rfl
    by_cases q : ∃ n, v = .int n
    · obtain ⟨n, rfl⟩ := q
      have := ih (ns ++ [n]) (by simpa [Nat.add_assoc, Nat.add_comm 1] using at_)
      simp only [known, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append] at this
      exact this
    · exact other _ _ fun n e => q ⟨n, e⟩

/-- A region that is an expression gives what the operations of the interpreter give, one by one in Python's order. -/
theorem arith_sound (name : String) (t : Calc) (parts : List (M X S Value)) (at_ : t.after 0 = some parts.length) :
    h.runtime.arith name t (fun ns => t.eval ns) [] parts = t.plain h.runtime parts :=
  arith_go h name t parts [] (by simpa using at_)
end

/-- What `split_sound` asks of each callee and its term. -/
def Fits (c : Callee) : Code → Prop
  | .pure code => c.pure = true ∧ Right c.fn code
  | .writes code => c.writer = true ∧ Writes c code

/-- The split function is the function: for every host, whatever its code does to the shared cells, to the names
or to who traces, and whether it raises. The end is the same value or the same exception, in the same world: what was
written before an exception is there, and nothing that comes after it has run. -/
theorem split_sound (p : Prog) (h : Host X S) (faithful : h.Faithful p) (codes : List Code) (pures : List.Forall₂ Fits p.callees codes)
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
    have sums : (fun name t parts => if t.after 0 = some parts.length then h.runtime.arith name t (fun ns => t.eval ns) [] parts
        else t.plain h.runtime parts) = fun _ t parts => t.plain h.runtime parts := by
      funext name t parts
      split <;> [exact arith_sound h name t parts (by assumption); rfl]
    rw [sums]
    refine congrArg (fun c => EStateM.run (p.run h.runtime c _ args) w)
      (funext fun k => funext fun f => funext fun args => ?_)
    rcases hk : p.callees[k]? with _ | c
    · rfl
    · obtain ⟨code, hc, hp⟩ : ∃ code, codes[k]? = some code ∧ Fits c code := by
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
      cases code <;> simp only [hc]
      · exact region_sound h hp.1 hp.2 f args
      · exact writes_sound h hp.1 hp.2 f args
  · rfl

section
variable (h : Host X S) (whole : List Value → M X S Value) (names : List String)
  (callee : Nat → Value → List Value → M X S Value) (calc_ : String → Calc → List (M X S Value) → M X S Value) (s : Slots Value)

mutual
theorem Exp.run_whole : (e : Exp) →
    e.run ({ h with whole } : Host X S).runtime names callee calc_ s = e.run h.runtime names callee calc_ s
  | .atom _ => rfl
  | .call _ args | .free _ args => by simp only [Exp.run, Args.run_whole args]; rfl
  | .arith _ _ parts => by simp only [Exp.run, Args.each_whole parts]
  | .attr e _ | .item e _ | .len e => by simp only [Exp.run, Exp.run_whole e]; rfl
  | .meth e _ args => by simp only [Exp.run, Exp.run_whole e, Args.run_whole args]; rfl
  | .bin _ a b | .same a b | .get a b => by simp only [Exp.run, Exp.run_whole a, Exp.run_whole b]; rfl
theorem Args.run_whole : (as : Args) →
    as.run ({ h with whole } : Host X S).runtime names callee calc_ s = as.run h.runtime names callee calc_ s
  | .nil => rfl
  | .cons a rest => by simp only [Args.run, Exp.run_whole a, Args.run_whole rest]
theorem Args.each_whole : (as : Args) →
    as.each ({ h with whole } : Host X S).runtime names callee calc_ s = as.each h.runtime names callee calc_ s
  | .nil => rfl
  | .cons a rest => by simp only [Args.each, Exp.run_whole a, Args.each_whole rest]
end

theorem Test.run_whole (t : Test) :
    t.run ({ h with whole } : Host X S).runtime names callee calc_ s = t.run h.runtime names callee calc_ s := by
  induction t <;> simp only [Test.run, Exp.run_whole, *] <;> rfl
end

theorem Block.run_whole (h : Host X S) (whole : List Value → M X S Value) (names : List String)
    (callee : Nat → Value → List Value → M X S Value) (calc_ : String → Calc → List (M X S Value) → M X S Value)
    (fr : Value) (b : Block) (s : Slots Value) (next : Slots Value → M X S Value) :
    b.run ({ h with whole } : Host X S).runtime names callee calc_ fr s next = b.run h.runtime names callee calc_ fr s next := by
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

theorem _root_.PastaLean.Split.Calc.plain_whole (h : Host X S) (whole : List Value → M X S Value) (t : Calc) (parts : List (M X S Value)) :
    t.plain ({ h with whole } : Host X S).runtime parts = t.plain h.runtime parts := by
  induction t with
  | bin _ _ _ ia ib => simp only [Calc.plain, ia, ib]; rfl
  | _ => rfl

/-- `Faithful` can be met, whatever the rest of the host does: by the interpreter that does what `Prog.python` says. -/
theorem faithful_met (p : Prog) (h : Host X S) : ({ h with whole := p.python h } : Host X S).Faithful p := by
  intro args w _
  refine congrArg (EStateM.run · w) ?_
  simp only [Prog.python, Prog.run, calls_whole, PastaLean.Split.Calc.plain_whole]
  exact congrArg (h.frame args) (funext fun fr => (Block.run_whole h _ _ _ _ fr p.body _ _).symm)

/-- An operation that raises ends the function: `next` does not run. -/
theorem stops (rt : Runtime (M X S) Value) (names : List String) (callee : Nat → Value → List Value → M X S Value)
    (calc_ : String → Calc → List (M X S Value) → M X S Value) (fr : Value) (e : Exp) (x : Nat)
    (rest : Block) (s : Slots Value) (next : Slots Value → M X S Value) {w w' : World S} {err : X}
    (h : (e.run rt names callee calc_ s).run w = .error err w') :
    ((Block.set x e rest).run rt names callee calc_ fr s next).run w = .error err w' := by
  simp only [Block.run]
  rw [run_bind, h]

end

/-! ## The emitted definition -/

theorem pyLen_toList (xs : Array Int) : pyLen xs = pyLen xs.toList := by simp [pyLen, PyLen.pyLen]
theorem pyGetItem_toList (xs : Array Int) (k : Int) : (pyGetItem xs k : Int) = pyGetItem xs.toList k := by
  rw [Lists.pyGetItem_array, Lists.pyGetItem_nth]
theorem pyIter_toList (xs : Array Int) : pyIter xs = pyIter xs.toList := rfl

/-- `Prog.split` in the shape of the emitted `do`. -/
macro "split_simp" : tactic => `(tactic| simp only [Prog.split, Prog.run, Block.run, Exp.run, Args.run, Args.each,
  Test.run, Calc.after, List.length_cons, List.length_nil, Atom.get,
  Slots.set, List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
  Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one,
  one_ne_zero, ↓reduceIte, bind_assoc, pure_bind, bind_pure, Kind.ty])

end PastaLean.Strict.Splits
