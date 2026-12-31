import PastaLean.PyVerify.Strict.Calls
import PastaLean.PyVerify.Strict.Bits
import Mathlib.Logic.Equiv.List

/-!
# Strict translation — functions of one file with branches, loops, item writes and `pop`, on the heap

What `Calls` has, and besides: `xs[k] = e`, `xs[k] += e`, `xs.pop()`, `//`, `%`, truth values, branches with a `return` in
them, and `for` over `range` or over a list, with integers that change in the body. The syntax is one tree: each step
holds what comes after it, and a branch holds the rest of the function on both sides, so a `return` in a branch needs
nothing of its own.

The state of a loop is the tuple of the integers that its body changes, in the order in which the function bound them,
then the number of the turn when the loop goes over a list. It is the state of the emitted loop too: both loops are
equal turn by turn, whether they end or not. A list is asked for its item at each turn, as it is then.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PastaLean.Strict.Blocks
open Lists (REnv Inside nth indexErrorAt argInts argRefs counted)
open Calls (WEnv argRows Allowed Grows Good There RowsThere Fit Apart)

/-- The lists of integers for a file that has none: its cells have no place for them, so each is stored as one integer. -/
@[reducible] noncomputable def intsAsInt {V : Type} [Storable V Int] : Storable V (List Int) where
  inject xs := Storable.inject (Encodable.encode xs : Int)
  project v := (Storable.project v : Option Int).bind fun n => Encodable.decode n.toNat
  project_inject xs := by simp [Storable.project_inject]

/-- Integers, lists, truth values and arguments; what is not of the kind that is read is a `misuse`, which the check
`typed` excludes. -/
inductive Term
  | lit (n : Int) | var (x : Nat) | neg (a : Term) | bin (o : Op) (a b : Term)
  /-- `a // b` and `a % b`. -/
  | quo (a b : Term) | rem (a b : Term)
  /-- `a & b`, `a | b`, `a ^ b`; and `a ** n`, where `n` is written in the source. -/
  | bits (o : Bits.Op) (a b : Term) | pow (a : Term) (n : Nat)
  | len (xs : Term) | rowCount (x : Nat) | item (xs k : Term) | pop (xs k : Term)
  | row (x : Nat) (k : Term) | new (items : Term)
  | call (f : Nat) (args : Term)
  | nil | int (a : Term) (rest : Term) | ref (a : Term) (rest : Term) | rows (x : Nat) (rest : Term) | holds (a : Term) (rest : Term)
  | truth (b : Bool) | cmp (o : Rel) (a b : Term)
  | not (a : Term) | both (a b : Term) | either (a b : Term)
  /-- A truth value in a variable. -/
  | flag (x : Nat)
  /-- `a o b o' c`: each part once, and none after a comparison that is false. -/
  | chain (a : Term) (rest : Term) | link (o : Rel) (b : Term) (rest : Term) | last (o : Rel) (b : Term)
  deriving Repr, DecidableEq, Inhabited

inductive Res | int | ref | bool | none
  deriving Repr, DecidableEq, Inhabited

/-- A name in the state of a loop, and whether it holds a truth value. -/
abbrev Slot := Nat × Bool

inductive Source
  /-- `range(n)`. -/
  | range (n : Term)
  /-- A list, asked for its item at each turn. -/
  | items (xs : Term)
  /-- A list that the body does not change: its items before the first turn. -/
  | kept (xs : Term)
  deriving Repr, DecidableEq, Inhabited

/-- A step, and what comes after it. -/
inductive Block
  | set (x : Nat) (a : Term) (k : Block) | bind (x : Nat) (a : Term) (k : Block)
  /-- `x = a` for a truth value. -/
  | mark (x : Nat) (a : Term) (k : Block)
  | push (xs a : Term) (k : Block)
  /-- `xs.remove(a)`. -/
  | remove (xs a : Term) (k : Block)
  /-- `xs[i] = a`: the value first. -/
  | put (xs i a : Term) (k : Block)
  /-- `xs[i] o= a`: the item is read before `a` is evaluated, and the place is looked at again for the write. -/
  | change (o : Op) (xs i a : Term) (k : Block)
  | call (res : Res) (f : Nat) (args : Term) (k : Block)
  /-- An integer that is dropped: `xs.pop()` as a statement. -/
  | drop (a : Term) (k : Block)
  | ite (c : Term) (yes no : Block)
  /-- `for i in src: body`, then `k`. `state` has the integers and the truth values bound before the loop that its body
  changes. -/
  | loop (i : Nat) (src : Source) (state : List Slot) (body k : Block)
  /-- The same with an `else`: `k` begins with it, and `broken` is what comes after a `break`. -/
  | loopElse (i : Nat) (src : Source) (state : List Slot) (body k broken : Block)
  | retInt (a : Term) | retRef (a : Term) | retBool (a : Term) | ret | raise (msg : String)
  /-- The end of a turn, and `break`. -/
  | next | stop
  deriving Repr, DecidableEq, Inhabited

structure Fn where
  params : List Ty
  res : Res
  body : Block
  deriving Repr, DecidableEq, Inhabited

/-! ## Meaning -/

/-- What a function does with its arguments; only the field of its result is used. -/
structure Meaning (V : Type) where
  int : List Arg → HeapM V Int
  ref : List Arg → HeapM V (Ref (List Int))
  bool : List Arg → HeapM V Bool
  unit : List Arg → HeapM V Unit

abbrev Table (V : Type) := Nat → Meaning V

def _root_.PastaLean.Strict.Rel.test : Rel → Int → Int → Bool
  | .lt, a, b => decide (a < b) | .le, a, b => decide (a ≤ b) | .gt, a, b => decide (a > b) | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => a == b | .ne, a, b => a != b

def _root_.PastaLean.Strict.Rel.sign : Rel → String
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def assignErrorAt (k : Int) : PyException := pyIndexFault "list assignment index out of range" k

theorem assignErrorAt_near {k : Int} (h : -2 ^ 63 ≤ k ∧ k < 2 ^ 63) :
    assignErrorAt k = .Raise "IndexError" "list assignment index out of range" := by
  simp only [assignErrorAt, pyIndexFault, h, and_self, ↓reduceIte]
/-- `xs.pop(k)` with no item `k`. -/
def popError (xs : List Int) (k : Int) : PyException :=
  if -2 ^ 63 ≤ k ∧ k < 2 ^ 63 then .Raise "IndexError" (if xs.length = 0 then "pop from empty list" else "pop index out of range")
  else .Raise "OverflowError" "Python int too large to convert to C ssize_t"
def removeError : PyException := .Raise "ValueError" "list.remove(x): x not in list"
def quoError : PyException := .Raise "ZeroDivisionError" "integer division or modulo by zero"
def remError : PyException := .Raise "ZeroDivisionError" "integer modulo by zero"

/-- The place of the item `k`, from the end if `k` is negative. -/
def spot (xs : List Int) (k : Int) : Nat := (if k < 0 then k + xs.length else k).toNat

/-! The state of a loop. `Slots` holds the names alone; `Tup B` the names, then something more. -/

/-- A truth value as the environment holds it. -/
def toFlag (n : Int) : Bool := n != 0
theorem flag_same (b : Bool) : toFlag (ofFlag b) = b := by cases b <;> rfl

@[reducible] def Slots : List Slot → Type
  | [] => Unit | [(_, false)] => Int | [(_, true)] => Bool
  | (_, false) :: x :: xs => Int × Slots (x :: xs) | (_, true) :: x :: xs => Bool × Slots (x :: xs)
def save (e : Env) : (xs : List Slot) → Slots xs
  | [] => () | [(x, false)] => e x | [(x, true)] => toFlag (e x)
  | (x, false) :: y :: xs => (e x, save e (y :: xs)) | (x, true) :: y :: xs => (toFlag (e x), save e (y :: xs))
def load : (xs : List Slot) → Slots xs → Env → Env
  | [], _, e => e | [(x, false)], v, e => e.set x v | [(x, true)], v, e => e.set x (ofFlag v)
  | (x, false) :: y :: xs, s, e => load (y :: xs) s.2 (e.set x s.1)
  | (x, true) :: y :: xs, s, e => load (y :: xs) s.2 (e.set x (ofFlag s.1))

@[reducible] def Tup (B : Type) : List Slot → Type
  | [] => B | (_, false) :: xs => Int × Tup B xs | (_, true) :: xs => Bool × Tup B xs
def saveT {B : Type} (e : Env) (b : B) : (xs : List Slot) → Tup B xs
  | [] => b | (x, false) :: xs => (e x, saveT e b xs) | (x, true) :: xs => (toFlag (e x), saveT e b xs)
def loadT {B : Type} : (xs : List Slot) → Tup B xs → Env → Env
  | [], _, e => e | (x, false) :: xs, s, e => loadT xs s.2 (e.set x s.1)
  | (x, true) :: xs, s, e => loadT xs s.2 (e.set x (ofFlag s.1))
def more {B : Type} : (xs : List Slot) → Tup B xs → B
  | [], b => b | (_, false) :: xs, s => more xs s.2 | (_, true) :: xs, s => more xs s.2

section
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))]

mutual
/-- Left to right, each part before the operation. -/
def Term.runInt (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V Int
  | .lit n => pure n
  | .var x => pure (e x)
  | .neg a => do return -(← a.runInt T e r w)
  | .bin o a b => do
    let m ← a.runInt T e r w
    let n ← b.runInt T e r w
    return o.eval m n
  | .bits o a b => do
    let m ← a.runInt T e r w
    let n ← b.runInt T e r w
    return o.eval m n
  | .pow a n => do return (← a.runInt T e r w) ^ n
  | .quo a b => do
    let m ← a.runInt T e r w
    let n ← b.runInt T e r w
    if n = 0 then throw quoError else return m.fdiv n
  | .rem a b => do
    let m ← a.runInt T e r w
    let n ← b.runInt T e r w
    if n = 0 then throw remError else return m.fmod n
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
  | .pop a k => do
    let c ← a.runRef T e r w
    let k ← k.runInt T e r w
    let xs ← readRef c
    if Inside xs k then do
      writeRef c (xs.eraseIdx (spot xs k))
      return nth xs k
    else throw (popError xs k)
  | .call f as => do (T f).int (← as.runArgs T e r w)
  | _ => misuse

def Term.runRef (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V (Ref (List Int))
  | .var x => pure (r x)
  | .row x k => do listRefAt (w x) (← k.runInt T e r w)
  | .new as => do alloc (← as.runInts T e r w)
  | .call f as => do (T f).ref (← as.runArgs T e r w)
  | _ => misuse

def Term.runBool (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V Bool
  | .truth b => pure b
  | .cmp o a b => do
    let m ← a.runInt T e r w
    let n ← b.runInt T e r w
    return o.test m n
  | .not a => do return !(← a.runBool T e r w)
  | .both a b => do if ← a.runBool T e r w then b.runBool T e r w else return false
  | .either a b => do if ← a.runBool T e r w then return true else b.runBool T e r w
  | .flag x => pure (toFlag (e x))
  | .chain a rest => do rest.runLinks T e r w (← a.runInt T e r w)
  | .call f as => do (T f).bool (← as.runArgs T e r w)
  | _ => misuse

/-- The comparisons that follow a part, which is `m`. -/
def Term.runLinks (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → Int → HeapM V Bool
  | .last o b, m => do return o.test m (← b.runInt T e r w)
  | .link o b rest, m => do
    let n ← b.runInt T e r w
    if o.test m n then rest.runLinks T e r w n else return false
  | _, _ => misuse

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
  | .holds a rest => do
    let v ← a.runBool T e r w
    let vs ← rest.runArgs T e r w
    return .flag v :: vs
  | _ => misuse

def Term.runInts (T : Table V) (e : Env) (r : REnv) (w : WEnv) : Term → HeapM V (List Int)
  | .nil => pure []
  | .int a rest => do
    let v ← a.runInt T e r w
    let vs ← rest.runInts T e r w
    return v :: vs
  | _ => misuse
end

/-- What is done where a path ends: in the function, or in a turn of a loop. -/
structure Ends (V γ : Type) where
  int : Int → HeapM V γ := fun _ => misuse
  ref : Ref (List Int) → HeapM V γ := fun _ => misuse
  bool : Bool → HeapM V γ := fun _ => misuse
  unit : HeapM V γ := misuse
  next : Env → HeapM V γ := fun _ => misuse
  stop : Env → HeapM V γ := fun _ => misuse

/-- `xs.remove(v)`: the first item that is `v` goes. -/
def takeOut (c : Ref (List Int)) (v : Int) : HeapM V Unit := do
  let xs ← readRef c
  if v ∈ xs then writeRef c (xs.erase v) else throw removeError

/-- `xs[k] = v`. -/
def store (c : Ref (List Int)) (k v : Int) : HeapM V Unit := do
  let xs ← readRef c
  if Inside xs k then writeRef c (xs.set (spot xs k) v) else throw (assignErrorAt k)

def Block.run (T : Table V) (w : WEnv) : Block → (γ : Type) → Ends V γ → Env → REnv → HeapM V γ
  | .set x a k, γ, E, e, r => do k.run T w γ E (e.set x (← a.runInt T e r w)) r
  | .bind x a k, γ, E, e, r => do k.run T w γ E e (r.set x (← a.runRef T e r w))
  | .mark x a k, γ, E, e, r => do k.run T w γ E (e.set x (ofFlag (← a.runBool T e r w))) r
  | .push xs a k, γ, E, e, r => do
    let c ← xs.runRef T e r w
    let v ← a.runInt T e r w
    modifyRef c (· ++ [v])
    k.run T w γ E e r
  | .remove xs a k, γ, E, e, r => do
    let c ← xs.runRef T e r w
    let v ← a.runInt T e r w
    takeOut c v
    k.run T w γ E e r
  | .put xs i a k, γ, E, e, r => do
    let v ← a.runInt T e r w
    let c ← xs.runRef T e r w
    let i ← i.runInt T e r w
    store c i v
    k.run T w γ E e r
  | .change o xs i a k, γ, E, e, r => do
    let c ← xs.runRef T e r w
    let i ← i.runInt T e r w
    let ys ← readRef c
    if Inside ys i then do
      let v ← a.runInt T e r w
      store c i (o.eval (nth ys i) v)
      k.run T w γ E e r
    else throw (indexErrorAt i)
  | .call res f as k, γ, E, e, r => do
    let vs ← as.runArgs T e r w
    match res with
    | .int => do let _ ← (T f).int vs; k.run T w γ E e r
    | .ref => do let _ ← (T f).ref vs; k.run T w γ E e r
    | .bool => do let _ ← (T f).bool vs; k.run T w γ E e r
    | .none => do (T f).unit vs; k.run T w γ E e r
  | .drop a k, γ, E, e, r => do let _ ← a.runInt T e r w; k.run T w γ E e r
  | .ite c yes no, γ, E, e, r => do if ← c.runBool T e r w then yes.run T w γ E e r else no.run T w γ E e r
  | .loop i (.range n) xs body k, γ, E, e, r => do
    let n ← n.runInt T e r w
    let s ← forIn (counted n) (save e xs) fun j s =>
      body.run T w (ForInStep (Slots xs)) { next := fun e => pure (.yield (save e xs)), stop := fun e => pure (.done (save e xs)) }
        ((load xs s e).set i j) r
    k.run T w γ E (load xs s e) r
  | .loop i (.items src) xs body k, γ, E, e, r => do
    let c ← src.runRef T e r w
    let _ ← readRef c
    let s ← forIn Lean.Loop.mk (saveT e (0 : Nat) xs) fun _ s => do
      match (← readRef c)[more xs s]? with
      | none => return .done s
      | some j =>
        body.run T w (ForInStep (Tup Nat xs)) {
          next := fun e => pure (.yield (saveT e (more xs s + 1) xs)), stop := fun e => pure (.done (saveT e (more xs s + 1) xs)) }
          ((loadT xs s e).set i j) r
    k.run T w γ E (loadT xs s e) r
  | .loop i (.kept src) xs body k, γ, E, e, r => do
    let ys ← readRef (← src.runRef T e r w)
    let s ← forIn ys (save e xs) fun j s =>
      body.run T w (ForInStep (Slots xs)) { next := fun e => pure (.yield (save e xs)), stop := fun e => pure (.done (save e xs)) }
        ((load xs s e).set i j) r
    k.run T w γ E (load xs s e) r
  | .loopElse i (.range n) xs body k broken, γ, E, e, r => do
    let n ← n.runInt T e r w
    let s ← forIn (counted n) (saveT e false xs) fun j s =>
      body.run T w (ForInStep (Tup Bool xs)) {
          next := fun e => pure (.yield (saveT e (more xs s) xs)), stop := fun e => pure (.done (saveT e true xs)) }
        ((loadT xs s e).set i j) r
    if more xs s then broken.run T w γ E (loadT xs s e) r else k.run T w γ E (loadT xs s e) r
  | .loopElse i (.kept src) xs body k broken, γ, E, e, r => do
    let ys ← readRef (← src.runRef T e r w)
    let s ← forIn ys (saveT e false xs) fun j s =>
      body.run T w (ForInStep (Tup Bool xs)) {
          next := fun e => pure (.yield (saveT e (more xs s) xs)), stop := fun e => pure (.done (saveT e true xs)) }
        ((loadT xs s e).set i j) r
    if more xs s then broken.run T w γ E (loadT xs s e) r else k.run T w γ E (loadT xs s e) r
  | .loopElse i (.items src) xs body k broken, γ, E, e, r => do
    let c ← src.runRef T e r w
    let _ ← readRef c
    let s ← forIn Lean.Loop.mk (saveT e (false, (0 : Nat)) xs) fun _ s => do
      match (← readRef c)[(more xs s).2]? with
      | none => return .done s
      | some j =>
        body.run T w (ForInStep (Tup (Bool × Nat) xs)) {
          next := fun e => pure (.yield (saveT e ((more xs s).1, (more xs s).2 + 1) xs)),
          stop := fun e => pure (.done (saveT e (true, (more xs s).2 + 1) xs)) }
          ((loadT xs s e).set i j) r
    if (more xs s).1 then broken.run T w γ E (loadT xs s e) r else k.run T w γ E (loadT xs s e) r
  | .retInt a, _, E, e, r => do E.int (← a.runInt T e r w)
  | .retRef a, _, E, e, r => do E.ref (← a.runRef T e r w)
  | .retBool a, _, E, e, r => do E.bool (← a.runBool T e r w)
  | .ret, _, E, _, _ => E.unit
  | .raise msg, _, _, _, _ => throw (.Raise "ValueError" msg)
  | .next, _, E, e, _ => E.next e
  | .stop, _, E, e, _ => E.stop e

def Fn.meaning (T : Table V) (fn : Fn) : Meaning V where
  int as := fn.body.run T (argRows as) Int { int := pure } (argInts as) (argRefs as)
  ref as := fn.body.run T (argRows as) (Ref (List Int)) { ref := pure } (argInts as) (argRefs as)
  bool as := fn.body.run T (argRows as) Bool { bool := pure } (argInts as) (argRefs as)
  unit as := fn.body.run T (argRows as) Unit { unit := pure () } (argInts as) (argRefs as)

/-- The functions, the last one first: the function `n` calls only those with a smaller number. -/
def table : List Fn → Table V
  | [], _ => ⟨fun _ => misuse, fun _ => misuse, fun _ => misuse, fun _ => misuse⟩
  | fn :: before, n => if n = before.length then fn.meaning (table before) else table before n
end

/-! ## The check -/

/-- No loop over a list that may grow. Nothing here says that one ends, so its function calls nothing and nothing calls it.
The other loops end. -/
def Block.plain : Block → Bool
  | .loop _ (.items _) .. | .loopElse _ (.items _) .. => false
  | .loop _ _ _ a k => a.plain && k.plain
  | .loopElse _ _ _ a k b => a.plain && k.plain && b.plain
  | .set _ _ k | .bind _ _ k | .mark _ _ k | .push _ _ k | .remove _ _ k | .put _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
  | .drop _ k => k.plain
  | .ite _ a b => a.plain && b.plain
  | _ => true

def Fn.plain (fn : Fn) : Bool := fn.body.plain

/-- The slots bound so far, by their kind, and the functions that may be called. -/
structure Known where
  ints : List Nat
  flags : List Nat
  refs : List Nat
  rows : List Nat
  fns : List Fn

def Known.fn? (k : Known) (f : Nat) : Option Fn :=
  if f < k.fns.length then k.fns[k.fns.length - 1 - f]?.filter (·.plain) else none

/-- What a term is asked for. -/
inductive Want | int | ref | bool | links | args (ts : List Ty) | ints
  deriving Repr, DecidableEq

/-- `f` may be called for `res`, with arguments that satisfy `fits`. -/
def Known.calls (k : Known) (f : Nat) (res : Res) (fits : List Ty → Bool) : Bool :=
  match k.fn? f with | some g => g.res == res && fits g.params | none => false

def Term.is (k : Known) : Term → Want → Bool
  | .lit _, .int => true
  | .var x, .int => k.ints.contains x
  | .var x, .ref => k.refs.contains x
  | .neg a, .int | .pow a _, .int => a.is k .int
  | .bin _ a b, .int | .bits _ a b, .int | .quo a b, .int | .rem a b, .int => a.is k .int && b.is k .int
  | .len a, .int => a.is k .ref
  | .rowCount x, .int => k.rows.contains x
  | .item a i, .int | .pop a i, .int => a.is k .ref && i.is k .int
  | .row x i, .ref => k.rows.contains x && i.is k .int
  | .new as, .ref => as.is k .ints
  | .call f as, .int => k.calls f .int fun ts => as.is k (.args ts)
  | .call f as, .ref => k.calls f .ref fun ts => as.is k (.args ts)
  | .call f as, .bool => k.calls f .bool fun ts => as.is k (.args ts)
  | .truth _, .bool => true
  | .cmp _ a b, .bool => a.is k .int && b.is k .int
  | .not a, .bool => a.is k .bool
  | .both a b, .bool | .either a b, .bool => a.is k .bool && b.is k .bool
  | .flag x, .bool => k.flags.contains x
  | .chain a rest, .bool => a.is k .int && rest.is k .links
  | .link _ b rest, .links => b.is k .int && rest.is k .links
  | .last _ b, .links => b.is k .int
  | .nil, .args [] => true
  | .int a rest, .args (.int :: ts) => a.is k .int && rest.is k (.args ts)
  | .ref a rest, .args (.ints :: ts) => a.is k .ref && rest.is k (.args ts)
  | .rows x rest, .args (.rows :: ts) => k.rows.contains x && rest.is k (.args ts)
  | .holds a rest, .args (.bool :: ts) => a.is k .bool && rest.is k (.args ts)
  | .nil, .ints => true
  | .int a rest, .ints => a.is k .int && rest.is k .ints
  | _, _ => false

/-- A function that is given integers and truth values only reaches no list of its caller. -/
def Known.apart (k : Known) (f : Nat) : Bool := (k.fn? f).any fun g => g.params.all fun t => t == .int || t == .bool

/-- The term changes no list that was there before. -/
def Term.quiet (k : Known) : Term → Bool
  | .pop .. => false
  | .call f as => k.apart f && as.quiet k
  | .neg a | .pow a _ | .len a | .new a | .row _ a | .rows _ a | .not a | .last _ a => a.quiet k
  | .bin _ a b | .bits _ a b | .quo a b | .rem a b | .item a b | .int a b | .ref a b | .holds a b | .cmp _ a b | .both a b
  | .either a b | .chain a b | .link _ a b =>
    a.quiet k && b.quiet k
  | _ => true

def Source.term : Source → Term | .range a | .items a | .kept a => a

/-- The block changes no list that was there before. -/
def Block.quiet (k : Known) : Block → Bool
  | .set _ a b | .bind _ a b | .mark _ a b | .drop a b => a.quiet k && b.quiet k
  | .push .. | .remove .. | .put .. | .change .. => false
  | .call _ f as b => k.apart f && as.quiet k && b.quiet k
  | .ite c a b => c.quiet k && a.quiet k && b.quiet k
  | .loop _ s _ a b => s.term.quiet k && a.quiet k && b.quiet k
  | .loopElse _ s _ a b c => s.term.quiet k && a.quiet k && b.quiet k && c.quiet k
  | .retInt a | .retRef a | .retBool a => a.quiet k
  | _ => true

/-- The source of a loop with this body. -/
def Source.typed (k : Known) (body : Block) : Source → Bool
  | .range n => n.is k .int | .items xs => xs.is k .ref | .kept xs => xs.is k .ref && body.quiet k && body.plain

/-- The integers and the truth values that a block binds. -/
def Block.sets : Block → List Nat
  | .set x _ k | .mark x _ k => x :: k.sets
  | .bind _ _ k | .push _ _ k | .remove _ _ k | .put _ _ _ k | .change _ _ _ _ k | .call _ _ _ k | .drop _ k => k.sets
  | .ite _ a b => a.sets ++ b.sets
  | .loop i _ _ a k => i :: a.sets ++ k.sets
  | .loopElse i _ _ a k b => i :: a.sets ++ k.sets ++ b.sets
  | _ => []

/-- The lists that a block binds. -/
def Block.binds : Block → List Nat
  | .bind x _ k => x :: k.binds
  | .set _ _ k | .mark _ _ k | .push _ _ k | .remove _ _ k | .put _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
  | .drop _ k => k.binds
  | .ite _ a b => a.binds ++ b.binds
  | .loop _ _ _ a k => a.binds ++ k.binds
  | .loopElse _ _ _ a k b => a.binds ++ k.binds ++ b.binds
  | _ => []

/-- What the body of a loop does to the names that were bound before it: `state` has the integers and the truth
values that it changes and no other, once each, and it binds no list again. -/
def Known.keeps (k : Known) (i : Nat) (state : List Slot) (body : Block) : Bool :=
  state.all (fun (x, flag) => (if flag then k.flags else k.ints).contains x && (i :: body.sets).contains x) &&
  decide (state.map (·.1)).Nodup &&
  (i :: body.sets).all (fun x => !(k.ints.contains x || k.flags.contains x) || (state.map (·.1)).contains x) &&
  body.binds.all (fun x => !k.refs.contains x)

/-- Where a path may end: with a result `res`, or in a turn. A name has one kind on each path. A name that a loop binds
first is not read after it: Python may have bound it, or not. -/
def Block.typed (res : Res) : Block → Bool → Known → Bool
  | .set x a rest, t, k =>
    a.is k .int && !k.refs.contains x && !k.rows.contains x && !k.flags.contains x &&
    rest.typed res t { k with ints := x :: k.ints }
  | .mark x a rest, t, k =>
    a.is k .bool && !k.refs.contains x && !k.rows.contains x && !k.ints.contains x &&
    rest.typed res t { k with flags := x :: k.flags }
  | .bind x a rest, t, k =>
    a.is k .ref && !k.ints.contains x && !k.rows.contains x && !k.flags.contains x &&
    rest.typed res t { k with refs := x :: k.refs }
  | .push xs a rest, t, k | .remove xs a rest, t, k => xs.is k .ref && a.is k .int && rest.typed res t k
  | .put xs i a rest, t, k => a.is k .int && xs.is k .ref && i.is k .int && rest.typed res t k
  | .change _ xs i a rest, t, k => xs.is k .ref && i.is k .int && a.is k .int && rest.typed res t k
  | .call g f as rest, t, k => k.calls f g (fun ts => as.is k (.args ts)) && rest.typed res t k
  | .drop a rest, t, k => a.is k .int && rest.typed res t k
  | .ite c a b, t, k => c.is k .bool && a.typed res t k && b.typed res t k
  | .loop i src state body rest, t, k =>
    src.typed k body && k.keeps i state body && !k.refs.contains i && !k.rows.contains i && !k.flags.contains i &&
    body.typed res true { k with ints := i :: k.ints } && rest.typed res t k
  | .loopElse i src state body rest broken, t, k =>
    src.typed k body && k.keeps i state body && !k.refs.contains i && !k.rows.contains i && !k.flags.contains i &&
    body.typed res true { k with ints := i :: k.ints } && rest.typed res t k && broken.typed res t k
  | .retInt a, t, k => !t && res == .int && a.is k .int
  | .retRef a, t, k => !t && res == .ref && a.is k .ref
  | .retBool a, t, k => !t && res == .bool && a.is k .bool
  | .ret, t, _ => !t && res == .none
  | .raise _, _, _ => true
  | .next, t, _ | .stop, t, _ => t

def Fn.typed (before : List Fn) (fn : Fn) : Bool :=
  fn.body.typed fn.res false ⟨Lists.slots .int fn.params, Lists.slots .bool fn.params, Lists.slots .ints fn.params, Lists.slots .rows fn.params,
    if fn.plain then before else []⟩

def typed : List Fn → Bool
  | [] => true
  | fn :: before => fn.typed before && typed before

/-! ## The emitted definitions -/

section
variable {V : Type}

/-- The emitted writes and reads that raise are those of the meaning. -/
theorem setItemM_eq [Storable V (List Int)] (c : Ref (List Int)) (k v : Int) :
    (setItemM c k v : HeapM V Unit) = store c k v := by
  change setItemRef c k v = _
  simp only [setItemRef, readItemRef, store, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun xs => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyIndexError?]
  by_cases h : Inside xs k
  · have h' := h
    simp only [Inside] at h'
    simp only [h', h, and_self, ↓reduceIte, pure_bind]
    refine congrArg (writeRef c) ?_
    simp only [pySetItem, PySetItem.setItem, spot, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hk : k < 0 <;> simp only [hk, ↓reduceIte] <;> try simp only [false_or]
    all_goals split <;> first | omega | rfl | rw [Int.add_comm]
  · have h' := h
    simp only [Inside] at h'
    simp only [h', h, ↓reduceIte]; rfl

theorem removeM_eq [Storable V (List Int)] (c : Ref (List Int)) (v : Int) : (removeM c v : HeapM V Unit) = takeOut c v := by
  change removeRef c v = _
  simp only [removeRef, takeOut]
  refine congrArg (Bind.bind _) (funext fun xs => ?_)
  simp only [PyRemoveError.removeError?]
  by_cases h : v ∈ xs
  · simp only [h, ↓reduceIte, orRaiseM, pure_bind]
    refine congrArg (writeRef c) ?_
    change pyListRemove xs v = _
    simp only [pyListRemove, List.erase_eq_eraseIdx, List.idxOf?, beq_eq_decide]
    have : (List.findIdx? (fun x => decide (x = v)) xs).isSome := by simp [h]
    split <;> simp_all
  · simp only [h, ↓reduceIte]; rfl

theorem popItemM_eq [Storable V (List Int)] (c : Ref (List Int)) (k : Int) :
    (popItemM c k : HeapM V Int) = readRef c >>= fun xs => if Inside xs k then
      writeRef c (xs.eraseIdx (spot xs k)) >>= fun _ => pure (nth xs k) else throw (popError xs k) := by
  change popItemRef c k = _
  simp only [popItemRef, readItemRef, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun xs => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyIndexError?]
  by_cases h : Inside xs k
  · have h' := h
    simp only [Inside] at h'
    simp only [h', h, and_self, ↓reduceIte, pure_bind, Lists.pyGetItem_nth]
    refine congrArg (· >>= _) (congrArg (writeRef c) ?_)
    simp only [pyDelItem, PyDelItem.delItem, spot, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : k < 0 <;> simp only [hk, ↓reduceIte] <;> split <;> first | omega | rfl | rw [Int.add_comm]
  · have h' := h
    simp only [Inside] at h'
    simp only [h', h, ↓reduceIte, popError]; rfl

theorem fdiv_eq (a b : Int) (h : b ≠ 0) : pyFloorDiv a b = a.fdiv b := by
  change (if b == 0 then _ else _) = _
  simp [h]

theorem fmod_eq (a b : Int) (h : b ≠ 0) : (a %ₚ b : Int) = a.fmod b := by
  change pyMod a b = _
  simp only [pyMod, beq_iff_eq, h, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [Int.fmod_eq_emod]
  have := Int.emod_nonneg a h
  have := Int.emod_lt_abs a h
  have := Int.dvd_iff_emod_eq_zero (a := b) (b := a)
  split_ifs <;> omega

/-- `<<` and `>>` by a number that is written. -/
theorem shiftLeft_eq (a n : Int) : pyShiftLeft a n = a * 2 ^ n.toNat := rfl
theorem shiftRight_eq (a n : Int) : pyShiftRight a n = a.fdiv (2 ^ n.toNat) := rfl
theorem pow_eq (a n : Int) : a ^ₚ n = a ^ n.toNat := rfl

theorem floorDivM_eq (a b : Int) :
    (pyFloorDivM a b : HeapM V Int) = if b = 0 then throw quoError else pure (a.fdiv b) := by
  by_cases h : b = 0
  · subst h; rfl
  · simp only [pyFloorDivM, pyDivError?, PyNumKind.isZero, h, ↓reduceIte, fdiv_eq a b h, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, not_false_eq_true, orRaiseM, pure_bind]

theorem modM_eq (a b : Int) :
    (pyModM a b : HeapM V Int) = if b = 0 then throw remError else pure (a.fmod b) := by
  by_cases h : b = 0
  · subst h; rfl
  · simp only [pyModM, pyDivError?, PyNumKind.isZero, h, ↓reduceIte, fmod_eq a b h, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, not_false_eq_true, orRaiseM, pure_bind]

theorem pure_ite {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (pure (if c then a else b) : HeapM V α) = if c then pure a else pure b := by split <;> rfl

/-! `and` and `or` are branches in the meaning: here too. -/

theorem ite_and {α : Type} (a b : Bool) (x y : α) :
    (if (a && b) = true then x else y) = if a = true then (if b = true then x else y) else y := by cases a <;> cases b <;> rfl
theorem ite_or {α : Type} (a b : Bool) (x y : α) :
    (if (a || b) = true then x else y) = if a = true then x else (if b = true then x else y) := by cases a <;> cases b <;> rfl
theorem ite_eq_false {α : Type} (a : Bool) (x y : α) :
    (if a = false then x else y) = if a = true then y else x := by cases a <;> rfl
theorem pure_and (a b : Bool) :
    (pure (a && b) : HeapM V Bool) = if a = true then pure b else pure false := by cases a <;> rfl
theorem pure_or (a b : Bool) :
    (pure (a || b) : HeapM V Bool) = if a = true then pure true else pure b := by cases a <;> rfl
theorem pure_decide (p : Prop) [Decidable p] :
    (pure (decide p) : HeapM V Bool) = if p then pure true else pure false := by by_cases h : p <;> simp [h]
theorem pure_beq (a b : Int) : (pure (a == b) : HeapM V Bool) = if a = b then pure true else pure false := by
  by_cases h : a = b
  · simp [h]
  · rw [beq_eq_false_iff_ne.2 h]; simp only [h, ↓reduceIte]
theorem pure_not (b : Bool) : (pure (!b) : HeapM V Bool) = if b = true then pure false else pure true := by cases b <;> rfl
/-- `and` and `or` as values: the part that decides. -/
theorem value_and (a b : Bool) [Decidable (a = true)] : (if a = true then b else a) = (a && b) := by cases a <;> simp
theorem value_or (a b : Bool) [Decidable (a = true)] : (if a = true then a else b) = (a || b) := by cases a <;> simp
theorem truthy_bool (b : Bool) : pyTruthy b = b := rfl

/-- Two branches on one condition. -/
theorem ite_both {α : Type} {c : Prop} [Decidable c] {a b a' b' : α} (yes : c → a = a') (no : ¬c → b = b') :
    (if c then a else b) = if c then a' else b' := by
  split
  · exact yes ‹_›
  · exact no ‹_›

/-- A branch on one side only: the other keeps the truth value. -/
theorem ite_right {α : Type} {c : Prop} [Decidable c] {x a b : α} (yes : c → x = a) (no : ¬c → x = b) :
    x = if c then a else b := by
  split
  · exact yes ‹_›
  · exact no ‹_›
theorem ite_left {α : Type} {c : Prop} [Decidable c] {x a b : α} (yes : c → a = x) (no : ¬c → b = x) :
    (if c then a else b) = x := (ite_right (fun h => (yes h).symm) (fun h => (no h).symm)).symm

macro "blocks_side" : tactic => `(tactic| with_reducible first
  | (refine ite_right (fun _ => ?_) (fun _ => ?_)) | (refine ite_left (fun _ => ?_) (fun _ => ?_)))

/-- Two loops with the same turns, and the same rest. -/
theorem loop_congr {ρ σ α β : Type} [ForIn (HeapM V) ρ α] {l : ρ} {s : σ} {f g : α → σ → HeapM V (ForInStep σ)}
    {h k : σ → HeapM V β} (turn : ∀ a s, f a s = g a s) (rest : ∀ s, h s = k s) :
    (forIn l s f >>= h) = (forIn l s g >>= k) := by
  rw [funext fun a => funext (turn a), funext rest]
/-- The same, when the function ends with the loop. -/
theorem loop_last {ρ σ α : Type} [ForIn (HeapM V) ρ α] {l : ρ} {s : σ} {f g : α → σ → HeapM V (ForInStep σ)}
    (turn : ∀ a s, f a s = g a s) : forIn l s f = forIn l s g := by
  rw [funext fun a => funext (turn a)]

/-- A function that touches no memory is emitted as a value: its steps, one after the other as actions. -/
theorem lift_bind {α β : Type} (x : Id α) (k : α → Id β) :
    (pure (Id.run (x >>= k)) : HeapM V β) = pure (Id.run x) >>= fun a => pure (Id.run (k a)) := by
  simp

theorem lift_ite {α : Type} {c : Prop} [Decidable c] (a b : Id α) :
    (pure (Id.run (if c then a else b)) : HeapM V α) = if c then pure (Id.run a) else pure (Id.run b) := by
  split <;> rfl

theorem lift_forIn {α σ : Type} (xs : List α) (s : σ) (f : α → σ → Id (ForInStep σ)) :
    (pure (Id.run (forIn xs s f)) : HeapM V σ) = forIn xs s fun a s => pure (Id.run (f a s)) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forIn_cons, lift_bind, pure_bind]
    cases h : Id.run (f x s) <;> simp [ih]
end

/-- First, for a function that is emitted as a value. -/
macro "blocks_lift" : tactic => `(tactic| simp (maxSteps := 2000000) only [dite_eq_ite, Lists.pyRange_counted, lift_bind,
  lift_ite, lift_forIn, Id.run_pure])

/-- The branches, before `blocks_simp`: the instance in `decide (pyLen xs < n)` still speaks of `pyLen` when
the rest is rewritten. -/
macro "blocks_truth" : tactic => `(tactic| simp (maxSteps := 2000000) only [dite_eq_ite, value_and, value_or, ite_and, ite_or, ite_eq_false,
  pure_and, pure_or, pure_decide, pure_beq, pure_not, bne, truthy_bool, Bool.not_and, Bool.not_or, Bool.not_not, ite_not, Bool.not_eq_true',
  decide_eq_true_eq, beq_iff_eq, bind_assoc, pure_bind, Lists.ite_bind, Lists.throw_bind, pure_ite, Bool.true_eq_false,
  Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])

/-- One normal form for both sides; `*` has what is known of the functions that are called. -/
macro "blocks_simp" : tactic => `(tactic| simp (maxSteps := 2000000) only [Fn.meaning, Block.run, store, takeOut, setItemM_eq, removeM_eq, popItemM_eq, floorDivM_eq,
  Bits.and_eq, Bits.or_eq, Bits.xor_eq, Bits.Op.eval, shiftLeft_eq, shiftRight_eq, pow_eq, Int.reduceToNat, Int.reducePow, Nat.reducePow,
  modM_eq, fdiv_eq, fmod_eq, not_false_eq_true, Calls.iterSizeM_eq, Calls.iterStepM_eq, Lists.pyRange_counted, Lists.pyIter_list,
  save, load, saveT, loadT, more, Prod.mk.eta, Term.runInt, Term.runRef, Term.runBool, Term.runLinks, Term.runArgs, Term.runInts, flag_same, argRows,
  Lists.argInts, Lists.argRefs, Op.eval, Rel.test, Env.set_apply, Lists.REnv.set, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
  OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, Int.reduceEq, Int.reduceNeg,
  ↓reduceIte, ↓reduceDIte, List.getElem?_cons_zero, List.getElem?_cons_succ, readRefM_eq, modifyRefM_eq, listRefAtM_eq,
  Lists.allocM_eq,  Lists.getItemM_eq, Lists.throw_bind, pyLen_list, pyAppend_eq, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int,
  bind_assoc, pure_bind, bind_pure, bind_pure_unit, Lists.ite_bind, pure_ite, dite_eq_ite, value_and, value_or, ite_and, ite_or, ite_eq_false,
  pure_and, pure_or, pure_decide, pure_beq, pure_not, bne, truthy_bool, decide_true, decide_false, Bool.not_and, Bool.not_or,
  Bool.not_not, ite_not, Calls.toString_text, decide_eq_true_eq, beq_iff_eq, ne_eq, Bool.not_eq_true', Bool.true_eq_false,
  Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.not_eq_eq_eq_not, *])

end PastaLean.Strict.Blocks
