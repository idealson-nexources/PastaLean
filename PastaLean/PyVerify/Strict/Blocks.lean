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
  /-- For a list of truth values, which only a name gives: `xs[k]`, `xs.pop(k)`, `len(xs)`, and the list as an argument. -/
  | flagItem (x : Nat) (k : Term) | flagPop (x : Nat) (k : Term) | flagSize (x : Nat) | flags (x : Nat) (rest : Term)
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
  /-- `range(a, b, s)`, with `s = 1` when the source has none. -/
  | steps (a b s : Term)
  /-- `enumerate(xs, a)`: the number is `p`; a list that is asked for its item at each turn. -/
  | numbered (p : Nat) (xs a : Term)
  /-- The same, when the body does not change the list. -/
  | numberedKept (p : Nat) (xs a : Term)
  /-- `while c`, which binds no name. -/
  | during (c : Term)
  /-- A list of truth values, asked for its item at each turn; and one that the body does not change. -/
  | marks (x : Nat) | marksKept (x : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A step, and what comes after it. -/
inductive Block
  | set (x : Nat) (a : Term) (k : Block) | bind (x : Nat) (a : Term) (k : Block)
  /-- `x = a` for a truth value. -/
  | mark (x : Nat) (a : Term) (k : Block)
  | push (xs a : Term) (k : Block)
  /-- `xs.append(a)` and `xs[i] = a` for a list of truth values. -/
  | flagPush (x : Nat) (a : Term) (k : Block) | flagPut (x : Nat) (i a : Term) (k : Block)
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
  /-- `return a` in a turn of a loop, for a function whose result is `res`. -/
  | out (res : Res) (a : Term)
  /-- A loop with a `return` in its turns: its state has the result first. -/
  | loopOut (res : Res) (i : Nat) (src : Source) (state : List Slot) (body k : Block)
  | loopElseOut (res : Res) (i : Nat) (src : Source) (state : List Slot) (body k broken : Block)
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
def stepError : PyException := .Raise "ValueError" "range() arg 3 must not be zero"
def quoError : PyException := .Raise "ZeroDivisionError" "integer division or modulo by zero"
def remError : PyException := .Raise "ZeroDivisionError" "integer modulo by zero"

/-- The place of the item `k`, from the end if `k` is negative. -/
def spot (xs : List Int) (k : Int) : Nat := (if k < 0 then k + xs.length else k).toNat

/-- How many turns `range(a, b, s)` has. -/
def stepCount (a b s : Int) : Nat := if 0 < s then ((b - a + s - 1) / s).toNat else ((a - b - s - 1) / -s).toNat
/-- The integers of `range(a, b, s)`: `mem_stepped`. -/
def stepped (a b s : Int) : List Int := (List.range (stepCount a b s)).map fun k : Nat => a + k * s

theorem mem_stepped {a b s x : Int} (h : s ≠ 0) :
    x ∈ stepped a b s ↔ ∃ k : Nat, x = a + k * s ∧ if 0 < s then x < b else b < x := by
  simp only [stepped, List.mem_map, List.mem_range, stepCount]
  refine exists_congr fun k => ?_
  by_cases p : 0 < s
  · simp only [p, ↓reduceIte, eq_comm (a := x)]
    refine ⟨fun ⟨lt, e⟩ => ⟨e, ?_⟩, fun ⟨e, lt⟩ => ⟨?_, e⟩⟩
    · have : ((k : Int) + 1) ≤ (b - a + s - 1) / s := by omega
      have := (Int.le_ediv_iff_mul_le p).mp this
      rw [Int.add_mul] at this; omega
    · have : ((k : Int) + 1) ≤ (b - a + s - 1) / s := (Int.le_ediv_iff_mul_le p).mpr (by rw [Int.add_mul]; omega)
      omega
  · have q : 0 < -s := by omega
    simp only [p, ↓reduceIte, eq_comm (a := x)]
    have m : (k : Int) * -s = -(k * s) := Int.mul_neg ..
    refine ⟨fun ⟨lt, e⟩ => ⟨e, ?_⟩, fun ⟨e, lt⟩ => ⟨?_, e⟩⟩
    · have : ((k : Int) + 1) ≤ (a - b - s - 1) / -s := by omega
      have := (Int.le_ediv_iff_mul_le q).mp this
      rw [Int.add_mul] at this; omega
    · have : ((k : Int) + 1) ≤ (a - b - s - 1) / -s := (Int.le_ediv_iff_mul_le q).mpr (by rw [Int.add_mul]; omega)
      omega

/-- The pairs of `enumerate(xs, n)`. -/
def numberedFrom (n : Int) : List Int → List (Int × Int)
  | [] => [] | x :: xs => (n, x) :: numberedFrom (n + 1) xs
theorem numbered_get : ∀ (xs : List Int) (n : Int) (k : Nat), (numberedFrom n xs)[k]? = xs[k]?.map fun x => (n + k, x)
  | [], _, _ => by simp [numberedFrom]
  | x :: xs, n, 0 => by simp [numberedFrom]
  | x :: xs, n, k + 1 => by
    simp only [numberedFrom, List.getElem?_cons_succ, numbered_get xs (n + 1) k]
    refine congrArg (Option.map · _) (funext fun _ => ?_)
    simp only [Prod.mk.injEq, and_true]; omega

/-! A list of truth values. The names have the addresses of all lists; the check says to which kind each leads. -/

def flagRef (r : Ref (List Int)) : Ref (List Bool) := ⟨r.addr⟩
theorem flagRef_mk (r : Ref (List Bool)) : flagRef ⟨r.addr⟩ = r := rfl

def FlagInside (xs : List Bool) (k : Int) : Prop := -(xs.length : Int) ≤ k ∧ k < xs.length
instance (xs : List Bool) (k : Int) : Decidable (FlagInside xs k) := inferInstanceAs (Decidable (_ ∧ _))
def flagSpot (xs : List Bool) (k : Int) : Nat := (if k < 0 then k + xs.length else k).toNat
/-- The item `k`, from the end if `k` is negative. The `False` outside is never read. -/
def flagNth (xs : List Bool) (k : Int) : Bool := if FlagInside xs k then xs[flagSpot xs k]?.getD false else false
def flagPopError (xs : List Bool) (k : Int) : PyException :=
  if -2 ^ 63 ≤ k ∧ k < 2 ^ 63 then .Raise "IndexError" (if xs.length = 0 then "pop from empty list" else "pop index out of range")
  else .Raise "OverflowError" "Python int too large to convert to C ssize_t"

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
variable {V : Type} [Storable V (List Int)] [Storable V (List (Ref (List Int)))] [Storable V (List Bool)]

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
  | .flagSize x => do
    let xs ← readRef (flagRef (r x))
    return (xs.length : Int)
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
  | .flagItem x k => do
    let k ← k.runInt T e r w
    let xs ← readRef (flagRef (r x))
    if FlagInside xs k then return flagNth xs k else throw (indexErrorAt k)
  | .flagPop x k => do
    let k ← k.runInt T e r w
    let xs ← readRef (flagRef (r x))
    if FlagInside xs k then do
      writeRef (flagRef (r x)) (xs.eraseIdx (flagSpot xs k))
      return flagNth xs k
    else throw (flagPopError xs k)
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
  | .flags x rest => do
    let vs ← rest.runArgs T e r w
    return .flags (flagRef (r x)) :: vs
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
@[reducible] def Res.type : Res → Type | .int => Int | .ref => Ref (List Int) | .bool => Bool | .none => Unit
/-- A result, if it is one of the kind that is asked for. -/
def Res.same : (a b : Res) → a.type → Option b.type
  | .int, .int, v => some v | .ref, .ref, v => some v | .bool, .bool, v => some v | .none, .none, v => some v | _, _, _ => Option.none

structure Ends (V γ : Type) where
  int : Int → HeapM V γ := fun _ => misuse
  ref : Ref (List Int) → HeapM V γ := fun _ => misuse
  bool : Bool → HeapM V γ := fun _ => misuse
  unit : HeapM V γ := misuse
  next : Env → HeapM V γ := fun _ => misuse
  stop : Env → HeapM V γ := fun _ => misuse
  /-- A `return` in a turn, with what the names are there. -/
  out : (res : Res) → res.type → Env → HeapM V γ := fun _ _ _ => misuse

/-- `xs.remove(v)`: the first item that is `v` goes. -/
def takeOut (c : Ref (List Int)) (v : Int) : HeapM V Unit := do
  let xs ← readRef c
  if v ∈ xs then writeRef c (xs.erase v) else throw removeError

/-- `xs[k] = v`. -/
def store (c : Ref (List Int)) (k v : Int) : HeapM V Unit := do
  let xs ← readRef c
  if Inside xs k then writeRef c (xs.set (spot xs k) v) else throw (assignErrorAt k)

def flagStore (c : Ref (List Bool)) (k : Int) (v : Bool) : HeapM V Unit := do
  let xs ← readRef c
  if FlagInside xs k then writeRef c (xs.set (flagSpot xs k) v) else throw (assignErrorAt k)

/-- What a loop goes over: the values of a list that is known before the first turn, or a list of the heap, whose item `n` is
asked for at the turn `n`; and what the names of the loop are for each. A `while` has a test for each turn. -/
def Source.over (T : Table V) (e : Env) (r : REnv) (w : WEnv) (i : Nat) {δ : Type}
    (known : (α : Type) → List α → (α → Env → Env) → HeapM V δ)
    (live : (β α : Type) → [Storable V (List β)] → Ref (List β) → (Nat → β → α) → (α → Env → Env) → HeapM V δ)
    (test : (Env → HeapM V Bool) → HeapM V δ) : Source → HeapM V δ
  | .during c => test fun e => c.runBool T e r w
  | .range n => do known Int (counted (← n.runInt T e r w)) fun j e => e.set i j
  | .items xs => do
    let c ← xs.runRef T e r w
    let _ ← readRef c
    live Int Int c (fun _ j => j) fun j e => e.set i j
  | .kept xs => do known Int (← readRef (← xs.runRef T e r w)) fun j e => e.set i j
  | .steps a b s => do
    let a ← a.runInt T e r w
    let b ← b.runInt T e r w
    let s ← s.runInt T e r w
    if s = 0 then throw stepError else known Int (stepped a b s) fun j e => e.set i j
  | .numbered p xs a => do
    let c ← xs.runRef T e r w
    let _ ← readRef c
    let a ← a.runInt T e r w
    live Int (Int × Int) c (fun n x => (a + n, x)) fun j e => (e.set p j.1).set i j.2
  | .numberedKept p xs a => do
    let xs ← readRef (← xs.runRef T e r w)
    let a ← a.runInt T e r w
    known (Int × Int) (numberedFrom a xs) fun j e => (e.set p j.1).set i j.2
  | .marks x => do
    let _ ← readRef (flagRef (r x))
    live Bool Bool (flagRef (r x)) (fun _ j => j) fun j e => e.set i (ofFlag j)
  | .marksKept x => do known Bool (← readRef (flagRef (r x))) fun j e => e.set i (ofFlag j)

/-- A loop, with what a turn is and what comes after. -/
def looped {γ : Type} (T : Table V) (e : Env) (r : REnv) (w : WEnv) (i : Nat) (src : Source) (xs : List Slot)
    (turn : (γ : Type) → Ends V γ → Env → HeapM V γ) (rest : Env → HeapM V γ) : HeapM V γ :=
  src.over T e r w i
    (fun _ ys set => do
      let s ← forIn ys (save e xs) fun j s =>
        turn (ForInStep (Slots xs)) { next := fun e => pure (.yield (save e xs)), stop := fun e => pure (.done (save e xs)) }
          (set j (load xs s e))
      rest (load xs s e))
    (fun _ _ _ c item set => do
      let s ← forIn Lean.Loop.mk (saveT e (0 : Nat) xs) fun _ s => do
        match (← readRef c)[more xs s]?.map (item (more xs s)) with
        | none => return .done s
        | some j =>
          turn (ForInStep (Tup Nat xs)) {
            next := fun e => pure (.yield (saveT e (more xs s + 1) xs)), stop := fun e => pure (.done (saveT e (more xs s + 1) xs)) }
            (set j (loadT xs s e))
      rest (loadT xs s e))
    fun test => do
      let s ← forIn Lean.Loop.mk (save e xs) fun _ s => do
        if ← test (load xs s e) then
          turn _ { next := fun e => pure (.yield (save e xs)), stop := fun e => pure (.done (save e xs)) } (load xs s e)
        else return .done s
      rest (load xs s e)

/-- The same with an `else`: `rest true` is what comes after a `break`. -/
def loopedElse {γ : Type} (T : Table V) (e : Env) (r : REnv) (w : WEnv) (i : Nat) (src : Source) (xs : List Slot)
    (turn : (γ : Type) → Ends V γ → Env → HeapM V γ) (rest broken : Env → HeapM V γ) : HeapM V γ :=
  src.over T e r w i
    (fun _ ys set => do
      let s ← forIn ys (saveT e false xs) fun j s =>
        turn (ForInStep (Tup Bool xs)) {
            next := fun e => pure (.yield (saveT e (more xs s) xs)), stop := fun e => pure (.done (saveT e true xs)) }
          (set j (loadT xs s e))
      if more xs s then broken (loadT xs s e) else rest (loadT xs s e))
    (fun _ _ _ c item set => do
      let s ← forIn Lean.Loop.mk (saveT e (false, (0 : Nat)) xs) fun _ s => do
        match (← readRef c)[(more xs s).2]?.map (item (more xs s).2) with
        | none => return .done s
        | some j =>
          turn (ForInStep (Tup (Bool × Nat) xs)) {
            next := fun e => pure (.yield (saveT e ((more xs s).1, (more xs s).2 + 1) xs)),
            stop := fun e => pure (.done (saveT e (true, (more xs s).2 + 1) xs)) }
            (set j (loadT xs s e))
      if (more xs s).1 then broken (loadT xs s e) else rest (loadT xs s e))
    fun test => do
      let s ← forIn Lean.Loop.mk (saveT e false xs) fun _ s => do
        if ← test (loadT xs s e) then
          turn _ { next := fun e => pure (.yield (saveT e (more xs s) xs)), stop := fun e => pure (.done (saveT e true xs)) } (loadT xs s e)
        else return .done s
      if more xs s then broken (loadT xs s e) else rest (loadT xs s e)

def Term.runRes (T : Table V) (e : Env) (r : REnv) (w : WEnv) (a : Term) : (res : Res) → HeapM V res.type
  | .int => a.runInt T e r w | .ref => a.runRef T e r w | .bool => a.runBool T e r w | .none => pure ()

/-- The result of the function stands in the state of the loop. -/
def leave {σ : Type} (res : Res) (at_ : Env → σ) (r : Res) (v : r.type) (e : Env) : HeapM V (ForInStep (Option res.type × σ)) :=
  match r.same res v with | some v => pure (.done (some v, at_ e)) | none => misuse

/-- `looped`, where a turn may end the function. -/
def loopedOut {γ : Type} (T : Table V) (e : Env) (r : REnv) (w : WEnv) (res : Res) (i : Nat) (src : Source) (xs : List Slot)
    (turn : (γ : Type) → Ends V γ → Env → HeapM V γ) (out : res.type → Env → HeapM V γ) (rest : Env → HeapM V γ) : HeapM V γ :=
  src.over T e r w i
    (fun _ ys set => do
      let s ← forIn ys ((none : Option res.type), save e xs) fun j s =>
        turn (ForInStep (Option res.type × Slots xs)) {
            next := fun e => pure (.yield (none, save e xs)), stop := fun e => pure (.done (none, save e xs)),
            out := leave res fun e => save e xs }
          (set j (load xs s.2 e))
      s.1.elim (rest (load xs s.2 e)) fun v => out v (load xs s.2 e))
    (fun _ _ _ c item set => do
      let s ← forIn Lean.Loop.mk ((none : Option res.type), saveT e (0 : Nat) xs) fun _ s => do
        match (← readRef c)[more xs s.2]?.map (item (more xs s.2)) with
        | none => return .done (none, s.2)
        | some j =>
          turn (ForInStep (Option res.type × Tup Nat xs)) {
            next := fun e => pure (.yield (none, saveT e (more xs s.2 + 1) xs)),
            stop := fun e => pure (.done (none, saveT e (more xs s.2 + 1) xs)),
            out := leave res fun e => saveT e (more xs s.2 + 1) xs }
            (set j (loadT xs s.2 e))
      s.1.elim (rest (loadT xs s.2 e)) fun v => out v (loadT xs s.2 e))
    fun test => do
      let s ← forIn Lean.Loop.mk ((none : Option res.type), save e xs) fun _ s => do
        if ← test (load xs s.2 e) then
          turn _ {
              next := fun e => pure (.yield (none, save e xs)), stop := fun e => pure (.done (none, save e xs)),
              out := leave res fun e => save e xs }
            (load xs s.2 e)
        else return .done (none, s.2)
      s.1.elim (rest (load xs s.2 e)) fun v => out v (load xs s.2 e)

def loopedElseOut {γ : Type} (T : Table V) (e : Env) (r : REnv) (w : WEnv) (res : Res) (i : Nat) (src : Source) (xs : List Slot)
    (turn : (γ : Type) → Ends V γ → Env → HeapM V γ) (out : res.type → Env → HeapM V γ) (rest broken : Env → HeapM V γ) : HeapM V γ :=
  src.over T e r w i
    (fun _ ys set => do
      let s ← forIn ys ((none : Option res.type), saveT e false xs) fun j s =>
        turn (ForInStep (Option res.type × Tup Bool xs)) {
            next := fun e => pure (.yield (none, saveT e (more xs s.2) xs)), stop := fun e => pure (.done (none, saveT e true xs)),
            out := leave res fun e => saveT e (more xs s.2) xs }
          (set j (loadT xs s.2 e))
      s.1.elim (if more xs s.2 then broken (loadT xs s.2 e) else rest (loadT xs s.2 e)) fun v => out v (loadT xs s.2 e))
    (fun _ _ _ c item set => do
      let s ← forIn Lean.Loop.mk ((none : Option res.type), saveT e (false, (0 : Nat)) xs) fun _ s => do
        match (← readRef c)[(more xs s.2).2]?.map (item (more xs s.2).2) with
        | none => return .done (none, s.2)
        | some j =>
          turn (ForInStep (Option res.type × Tup (Bool × Nat) xs)) {
            next := fun e => pure (.yield (none, saveT e ((more xs s.2).1, (more xs s.2).2 + 1) xs)),
            stop := fun e => pure (.done (none, saveT e (true, (more xs s.2).2 + 1) xs)),
            out := leave res fun e => saveT e ((more xs s.2).1, (more xs s.2).2 + 1) xs }
            (set j (loadT xs s.2 e))
      s.1.elim (if (more xs s.2).1 then broken (loadT xs s.2 e) else rest (loadT xs s.2 e)) fun v => out v (loadT xs s.2 e))
    fun test => do
      let s ← forIn Lean.Loop.mk ((none : Option res.type), saveT e false xs) fun _ s => do
        if ← test (loadT xs s.2 e) then
          turn _ {
              next := fun e => pure (.yield (none, saveT e (more xs s.2) xs)), stop := fun e => pure (.done (none, saveT e true xs)),
              out := leave res fun e => saveT e (more xs s.2) xs }
            (loadT xs s.2 e)
        else return .done (none, s.2)
      s.1.elim (if more xs s.2 then broken (loadT xs s.2 e) else rest (loadT xs s.2 e)) fun v => out v (loadT xs s.2 e)

def Block.run (T : Table V) (w : WEnv) : Block → (γ : Type) → Ends V γ → Env → REnv → HeapM V γ
  | .set x a k, γ, E, e, r => do k.run T w γ E (e.set x (← a.runInt T e r w)) r
  | .bind x a k, γ, E, e, r => do k.run T w γ E e (r.set x (← a.runRef T e r w))
  | .mark x a k, γ, E, e, r => do k.run T w γ E (e.set x (ofFlag (← a.runBool T e r w))) r
  | .push xs a k, γ, E, e, r => do
    let c ← xs.runRef T e r w
    let v ← a.runInt T e r w
    modifyRef c (· ++ [v])
    k.run T w γ E e r
  | .flagPush x a k, γ, E, e, r => do
    let v ← a.runBool T e r w
    modifyRef (flagRef (r x)) (· ++ [v])
    k.run T w γ E e r
  | .flagPut x i a k, γ, E, e, r => do
    let v ← a.runBool T e r w
    let i ← i.runInt T e r w
    flagStore (flagRef (r x)) i v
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
  | .loop i (.steps a b s) xs body k, γ, E, e, r =>
    looped T e r w i (.steps a b s) xs (fun γ E e => body.run T w γ E e r) fun e => k.run T w γ E e r
  | .loop i (.during c) xs body k, γ, E, e, r =>
    looped T e r w i (.during c) xs (fun γ E e => body.run T w γ E e r) fun e => k.run T w γ E e r
  | .loop i (.numbered p l a) xs body k, γ, E, e, r =>
    looped T e r w i (.numbered p l a) xs (fun γ E e => body.run T w γ E e r) fun e => k.run T w γ E e r
  | .loop i (.numberedKept p l a) xs body k, γ, E, e, r =>
    looped T e r w i (.numberedKept p l a) xs (fun γ E e => body.run T w γ E e r) fun e => k.run T w γ E e r
  | .loop i (.marks x) xs body k, γ, E, e, r =>
    looped T e r w i (.marks x) xs (fun γ E e => body.run T w γ E e r) fun e => k.run T w γ E e r
  | .loop i (.marksKept x) xs body k, γ, E, e, r =>
    looped T e r w i (.marksKept x) xs (fun γ E e => body.run T w γ E e r) fun e => k.run T w γ E e r
  | .loopElse i (.steps a b s) xs body k broken, γ, E, e, r =>
    loopedElse T e r w i (.steps a b s) xs (fun γ E e => body.run T w γ E e r) (fun e => k.run T w γ E e r) fun e => broken.run T w γ E e r
  | .loopElse i (.during c) xs body k broken, γ, E, e, r =>
    loopedElse T e r w i (.during c) xs (fun γ E e => body.run T w γ E e r) (fun e => k.run T w γ E e r) fun e => broken.run T w γ E e r
  | .loopElse i (.numbered p l a) xs body k broken, γ, E, e, r =>
    loopedElse T e r w i (.numbered p l a) xs (fun γ E e => body.run T w γ E e r) (fun e => k.run T w γ E e r) fun e => broken.run T w γ E e r
  | .loopElse i (.numberedKept p l a) xs body k broken, γ, E, e, r =>
    loopedElse T e r w i (.numberedKept p l a) xs (fun γ E e => body.run T w γ E e r) (fun e => k.run T w γ E e r) fun e => broken.run T w γ E e r
  | .loopElse i (.marks x) xs body k broken, γ, E, e, r =>
    loopedElse T e r w i (.marks x) xs (fun γ E e => body.run T w γ E e r) (fun e => k.run T w γ E e r) fun e => broken.run T w γ E e r
  | .loopElse i (.marksKept x) xs body k broken, γ, E, e, r =>
    loopedElse T e r w i (.marksKept x) xs (fun γ E e => body.run T w γ E e r) (fun e => k.run T w γ E e r) fun e => broken.run T w γ E e r
  | .loopOut res i src xs body k, γ, E, e, r =>
    loopedOut T e r w res i src xs (fun γ E e => body.run T w γ E e r) (E.out res) fun e => k.run T w γ E e r
  | .loopElseOut res i src xs body k broken, γ, E, e, r =>
    loopedElseOut T e r w res i src xs (fun γ E e => body.run T w γ E e r) (E.out res) (fun e => k.run T w γ E e r)
      fun e => broken.run T w γ E e r
  | .out res a, _, E, e, r => do E.out res (← a.runRes T e r w res) e
  | .retInt a, _, E, e, r => do E.int (← a.runInt T e r w)
  | .retRef a, _, E, e, r => do E.ref (← a.runRef T e r w)
  | .retBool a, _, E, e, r => do E.bool (← a.runBool T e r w)
  | .ret, _, E, _, _ => E.unit
  | .raise msg, _, _, _, _ => throw (.Raise "ValueError" msg)
  | .next, _, E, e, _ => E.next e
  | .stop, _, E, e, _ => E.stop e

/-- A `return` in a loop of the function gives the result. -/
def result {res : Res} (r : Res) (v : r.type) (_ : Env) : HeapM V res.type :=
  match r.same res v with | some v => pure v | none => misuse

def Fn.meaning (T : Table V) (fn : Fn) : Meaning V where
  int as := fn.body.run T (argRows as) Int { int := pure, out := result (res := .int) } (argInts as) (argRefs as)
  ref as := fn.body.run T (argRows as) (Ref (List Int)) { ref := pure, out := result (res := .ref) } (argInts as) (argRefs as)
  bool as := fn.body.run T (argRows as) Bool { bool := pure, out := result (res := .bool) } (argInts as) (argRefs as)
  unit as := fn.body.run T (argRows as) Unit { unit := pure (), out := result (res := .none) } (argInts as) (argRefs as)

/-- The functions, the last one first: the function `n` calls only those with a smaller number. -/
def table : List Fn → Table V
  | [], _ => ⟨fun _ => misuse, fun _ => misuse, fun _ => misuse, fun _ => misuse⟩
  | fn :: before, n => if n = before.length then fn.meaning (table before) else table before n
end

/-! ## The check -/

/-- A list that is asked for its item at each turn. -/
def Source.live : Source → Bool | .items _ | .numbered .. | .marks _ => true | _ => false

/-- No loop over a list that may grow. Nothing here says that one ends, so its function calls nothing and nothing calls it.
The other loops end. -/
def Block.plain : Block → Bool
  | .loop _ (.items _) .. | .loopElse _ (.items _) .. | .loop _ (.numbered ..) .. | .loopElse _ (.numbered ..) ..
  | .loop _ (.marks _) .. | .loopElse _ (.marks _) .. => false
  | .loopOut _ _ s _ a k => !s.live && a.plain && k.plain
  | .loopElseOut _ _ s _ a k b => !s.live && a.plain && k.plain && b.plain
  | .loop _ _ _ a k => a.plain && k.plain
  | .loopElse _ _ _ a k b => a.plain && k.plain && b.plain
  | .set _ _ k | .bind _ _ k | .mark _ _ k | .push _ _ k | .flagPush _ _ k | .flagPut _ _ _ k | .remove _ _ k | .put _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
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
  /-- The lists of truth values. -/
  flagRefs : List Nat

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
  | .flagItem x i, .bool | .flagPop x i, .bool => k.flagRefs.contains x && i.is k .int
  | .flagSize x, .int => k.flagRefs.contains x
  | .chain a rest, .bool => a.is k .int && rest.is k .links
  | .link _ b rest, .links => b.is k .int && rest.is k .links
  | .last _ b, .links => b.is k .int
  | .nil, .args [] => true
  | .int a rest, .args (.int :: ts) => a.is k .int && rest.is k (.args ts)
  | .ref a rest, .args (.ints :: ts) => a.is k .ref && rest.is k (.args ts)
  | .rows x rest, .args (.rows :: ts) => k.rows.contains x && rest.is k (.args ts)
  | .flags x rest, .args (.flags :: ts) => k.flagRefs.contains x && rest.is k (.args ts)
  | .holds a rest, .args (.bool :: ts) => a.is k .bool && rest.is k (.args ts)
  | .nil, .ints => true
  | .int a rest, .ints => a.is k .int && rest.is k .ints
  | _, _ => false

/-- A function that is given integers and truth values only reaches no list of its caller. -/
def Known.apart (k : Known) (f : Nat) : Bool := (k.fn? f).any fun g => g.params.all fun t => t == .int || t == .bool

/-- The term changes no list that was there before. -/
def Term.quiet (k : Known) : Term → Bool
  | .pop .. | .flagPop .. => false
  | .call f as => k.apart f && as.quiet k
  | .neg a | .pow a _ | .len a | .new a | .row _ a | .rows _ a | .not a | .last _ a | .flagItem _ a | .flags _ a => a.quiet k
  | .bin _ a b | .bits _ a b | .quo a b | .rem a b | .item a b | .int a b | .ref a b | .holds a b | .cmp _ a b | .both a b
  | .either a b | .chain a b | .link _ a b =>
    a.quiet k && b.quiet k
  | _ => true

/-- What the source is made of changes no list that was there before. -/
def Source.quiet (k : Known) : Source → Bool
  | .range a | .items a | .kept a | .during a => a.quiet k
  | .steps a b s => a.quiet k && b.quiet k && s.quiet k
  | .numbered _ xs a | .numberedKept _ xs a => xs.quiet k && a.quiet k
  | .marks _ | .marksKept _ => true

/-- The block changes no list that was there before. -/
def Block.quiet (k : Known) : Block → Bool
  | .set _ a b | .bind _ a b | .mark _ a b | .drop a b => a.quiet k && b.quiet k
  | .push .. | .remove .. | .put .. | .change .. | .flagPush .. | .flagPut .. => false
  | .call _ f as b => k.apart f && as.quiet k && b.quiet k
  | .ite c a b => c.quiet k && a.quiet k && b.quiet k
  | .loop _ s _ a b | .loopOut _ _ s _ a b => s.quiet k && a.quiet k && b.quiet k
  | .loopElse _ s _ a b c | .loopElseOut _ _ s _ a b c => s.quiet k && a.quiet k && b.quiet k && c.quiet k
  | .retInt a | .retRef a | .retBool a | .out _ a => a.quiet k
  | _ => true

/-! The end of a `while`: its test has a part `lo < hi` or `lo <= hi`, and on each path of a turn that comes back to the
test, `lo` and `hi` have come nearer. -/

/-- The integers that a term reads by their names. -/
def Term.vars : Term → List Nat | .var x => [x] | .neg a => a.vars | .bin _ a b => a.vars ++ b.vars | _ => []
/-- The lists whose length a term reads. -/
def Term.sizes : Term → List Nat | .len (.var y) => [y] | .neg a => a.sizes | .bin _ a b => a.sizes ++ b.sizes | _ => []
/-- Sums and products of names, numbers and lengths. -/
def Term.flat : Term → Bool | .lit _ | .var _ | .len (.var _) => true | .neg a => a.flat | .bin _ a b => a.flat && b.flat | _ => false

/-- The parts of a test that must hold for a turn, as `lo ≤ hi`; the flag: then `1 ≤ hi`. -/
def Term.pairs : Term → List (Term × Term × Bool)
  | .cmp .lt a b | .cmp .gt b a => [(a, b, match a with | .lit n => decide (0 ≤ n) | _ => false)]
  | .cmp .le a b | .cmp .ge b a => [(a, b, match a with | .lit n => decide (1 ≤ n) | _ => false)]
  | .both a b => a.pairs ++ b.pairs
  | _ => []

/-- `y + c`, for the number `c`. -/
def Term.moved (y : Nat) : Term → Option Int
  | .var z => if z = y then some 0 else none
  | .bin .add a (.lit c) => (a.moved y).map (· + c)
  | .bin .add (.lit c) a => (a.moved y).map (c + ·)
  | .bin .sub a (.lit c) => (a.moved y).map (· - c)
  | _ => none

/-- `y // c` with `2 ≤ c`. -/
def Term.halves (y : Nat) : Term → Bool | .quo (.var z) (.lit c) => z == y && decide (2 ≤ c) | _ => false

/-- On each path to the end of the turn, `hi - lo` is less than at its start, by at least 1; here it is less by `d`. `first`:
nothing that they read has changed. -/
def Block.nears (lo hi : Term) (pos : Bool) (state : List Slot) : Block → Bool → Int → Bool
  | .next, _, d => decide (1 ≤ d)
  | .set y a k, first, d =>
    if (lo.vars ++ hi.vars).contains y then
      state.contains (y, false) &&
        if lo == .var y && !hi.vars.contains y then
          match a.moved y with | some c => k.nears lo hi pos state false (d + c) | none => false
        else hi == .var y && !lo.vars.contains y &&
          match a.moved y with
          | some c => k.nears lo hi pos state false (d - c)
          | none => first && pos && a.halves y && k.nears lo hi pos state false 1
    else k.nears lo hi pos state first d
  | .mark y _ k, first, d => !(lo.vars ++ hi.vars).contains y && k.nears lo hi pos state first d
  | .bind _ _ k, first, d | .push _ _ k, first, d | .flagPush _ _ k, first, d | .flagPut _ _ _ k, first, d | .remove _ _ k, first, d | .put _ _ _ k, first, d | .change _ _ _ _ k, first, d
  | .call _ _ _ k, first, d | .drop _ k, first, d => k.nears lo hi pos state first d
  | .ite _ a b, first, d => a.nears lo hi pos state first d && b.nears lo hi pos state first d
  | .loop _ _ xs _ k, first, d | .loopOut _ _ _ xs _ k, first, d =>
    (lo.vars ++ hi.vars).all (fun y => !(xs.map (·.1)).contains y) && k.nears lo hi pos state first d
  | .loopElse _ _ xs _ k b, first, d | .loopElseOut _ _ _ xs _ k b, first, d =>
    (lo.vars ++ hi.vars).all (fun y => !(xs.map (·.1)).contains y) && k.nears lo hi pos state first d && b.nears lo hi pos state first d
  | _, _, _ => true

/-- A `while` with this test and this body ends, unless a turn raises. A length that the test reads must stay: then nothing writes. -/
def Term.finishes (k : Known) (state : List Slot) (body : Block) (c : Term) : Bool :=
  c.pairs.any fun (lo, hi, pos) => lo.flat && hi.flat && (lo.vars ++ hi.vars).all (fun y => !state.contains (y, true)) &&
    ((lo.sizes ++ hi.sizes).isEmpty || (c.quiet k && body.quiet k && body.plain && (lo.sizes ++ hi.sizes).all k.refs.contains)) &&
    body.nears lo hi pos state true 0

/-- The source of a loop with this body. -/
def Source.typed (k : Known) (state : List Slot) (body : Block) : Source → Bool
  | .during c => c.is k .bool && c.finishes k state body
  | .range n => n.is k .int | .items xs => xs.is k .ref | .kept xs => xs.is k .ref && body.quiet k && body.plain
  | .steps a b s => a.is k .int && b.is k .int && s.is k .int
  | .numbered _ xs a => xs.is k .ref && a.is k .int
  | .numberedKept _ xs a => xs.is k .ref && body.quiet k && body.plain && a.is k .int && a.quiet k
  | .marks x => k.flagRefs.contains x | .marksKept x => k.flagRefs.contains x && body.quiet k && body.plain

/-- The names that the source binds at each turn: with the number of `enumerate`; a `while` binds none. -/
def Source.names (i : Nat) : Source → List Nat
  | .during _ => []
  | .numbered p .. | .numberedKept p .. => [i, p]
  | _ => [i]

/-- What is known in a turn: the names that the source binds are integers, or a truth value. -/
def Source.enter (i : Nat) (k : Known) : Source → Known
  | .marks _ | .marksKept _ => { k with flags := i :: k.flags }
  | s => { k with ints := s.names i ++ k.ints }
/-- A name that holds an integer is no item of a list of truth values. -/
def Source.apart (i : Nat) (k : Known) : Source → Bool
  | .marks _ | .marksKept _ => !k.ints.contains i | _ => true

/-- The integers and the truth values that a block binds. -/
def Block.sets : Block → List Nat
  | .set x _ k | .mark x _ k => x :: k.sets
  | .bind _ _ k | .push _ _ k | .flagPush _ _ k | .flagPut _ _ _ k | .remove _ _ k | .put _ _ _ k | .change _ _ _ _ k | .call _ _ _ k | .drop _ k => k.sets
  | .ite _ a b => a.sets ++ b.sets
  | .loop i s _ a k | .loopOut _ i s _ a k => s.names i ++ a.sets ++ k.sets
  | .loopElse i s _ a k b | .loopElseOut _ i s _ a k b => s.names i ++ a.sets ++ k.sets ++ b.sets
  | _ => []

/-- The lists that a block binds. -/
def Block.binds : Block → List Nat
  | .bind x _ k => x :: k.binds
  | .set _ _ k | .mark _ _ k | .push _ _ k | .flagPush _ _ k | .flagPut _ _ _ k | .remove _ _ k | .put _ _ _ k | .change _ _ _ _ k | .call _ _ _ k
  | .drop _ k => k.binds
  | .ite _ a b => a.binds ++ b.binds
  | .loop _ _ _ a k | .loopOut _ _ _ _ a k => a.binds ++ k.binds
  | .loopElse _ _ _ a k b | .loopElseOut _ _ _ _ a k b => a.binds ++ k.binds ++ b.binds
  | _ => []

/-- What the body of a loop does to the names that were bound before it: `state` has the integers and the truth
values that it changes and no other, once each, and it binds no list again. -/
def Known.keeps (k : Known) (names : List Nat) (state : List Slot) (body : Block) : Bool :=
  state.all (fun (x, flag) => (if flag then k.flags else k.ints).contains x && (names ++ body.sets).contains x) &&
  decide (state.map (·.1)).Nodup &&
  (names ++ body.sets).all (fun x => !(k.ints.contains x || k.flags.contains x) || (state.map (·.1)).contains x) &&
  body.binds.all (fun x => !k.refs.contains x)

/-- The names of a loop are different ones, and hold no list and no truth value. -/
def Known.fresh (k : Known) (xs : List Nat) : Bool :=
  decide xs.Nodup && xs.all fun x => !k.refs.contains x && !k.rows.contains x && !k.flags.contains x && !k.flagRefs.contains x

/-- Where a block stands: outside of every loop, in a turn, or in a turn of loops that may all be left by a `return`. -/
inductive Place | top | turn | out
  deriving DecidableEq

/-- What a `return` gives. -/
def Term.gives (k : Known) (a : Term) : Res → Bool
  | .int => a.is k .int | .ref => a.is k .ref | .bool => a.is k .bool | .none => true

/-- Where a path may end: with a result `res`, or in a turn. A name has one kind on each path. A name that a loop binds
first is not read after it: Python may have bound it, or not. -/
def Block.typed (res : Res) : Block → Place → Known → Bool
  | .set x a rest, t, k =>
    a.is k .int && !k.refs.contains x && !k.rows.contains x && !k.flags.contains x && !k.flagRefs.contains x &&
    rest.typed res t { k with ints := x :: k.ints }
  | .mark x a rest, t, k =>
    a.is k .bool && !k.refs.contains x && !k.rows.contains x && !k.ints.contains x && !k.flagRefs.contains x &&
    rest.typed res t { k with flags := x :: k.flags }
  | .bind x a rest, t, k =>
    a.is k .ref && !k.ints.contains x && !k.rows.contains x && !k.flags.contains x && !k.flagRefs.contains x &&
    rest.typed res t { k with refs := x :: k.refs }
  | .push xs a rest, t, k | .remove xs a rest, t, k => xs.is k .ref && a.is k .int && rest.typed res t k
  | .flagPush x a rest, t, k => k.flagRefs.contains x && a.is k .bool && rest.typed res t k
  | .flagPut x i a rest, t, k => k.flagRefs.contains x && a.is k .bool && i.is k .int && rest.typed res t k
  | .put xs i a rest, t, k => a.is k .int && xs.is k .ref && i.is k .int && rest.typed res t k
  | .change _ xs i a rest, t, k => xs.is k .ref && i.is k .int && a.is k .int && rest.typed res t k
  | .call g f as rest, t, k => k.calls f g (fun ts => as.is k (.args ts)) && rest.typed res t k
  | .drop a rest, t, k => a.is k .int && rest.typed res t k
  | .ite c a b, t, k => c.is k .bool && a.typed res t k && b.typed res t k
  | .loop i src state body rest, t, k =>
    src.typed k state body && k.keeps (src.names i) state body && k.fresh (src.names i) && src.apart i k &&
    body.typed res .turn (src.enter i k) && rest.typed res t k
  | .loopElse i src state body rest broken, t, k =>
    src.typed k state body && k.keeps (src.names i) state body && k.fresh (src.names i) && src.apart i k &&
    body.typed res .turn (src.enter i k) && rest.typed res t k && broken.typed res t k
  | .retInt a, t, k => t == .top && res == .int && a.is k .int
  | .retRef a, t, k => t == .top && res == .ref && a.is k .ref
  | .retBool a, t, k => t == .top && res == .bool && a.is k .bool
  | .ret, t, _ => t == .top && res == .none
  | .raise _, _, _ => true
  | .next, t, _ | .stop, t, _ => t != .top
  | .out r a, t, k => t == .out && r == res && a.gives k r
  | .loopOut r i src state body rest, t, k =>
    t != .turn && r == res && (src.typed k state body && k.keeps (src.names i) state body && k.fresh (src.names i) && src.apart i k &&
    body.typed res .out (src.enter i k) && rest.typed res t k)
  | .loopElseOut r i src state body rest broken, t, k =>
    t != .turn && r == res && (src.typed k state body && k.keeps (src.names i) state body && k.fresh (src.names i) && src.apart i k &&
    body.typed res .out (src.enter i k) && rest.typed res t k && broken.typed res t k)

def Fn.typed (before : List Fn) (fn : Fn) : Bool :=
  fn.body.typed fn.res .top ⟨Lists.slots .int fn.params, Lists.slots .bool fn.params, Lists.slots .ints fn.params, Lists.slots .rows fn.params,
    if fn.plain then before else [], Lists.slots .flags fn.params⟩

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

theorem flagStoreM_eq [Storable V (List Bool)] (c : Ref (List Bool)) (k : Int) (v : Bool) :
    (setItemM c k v : HeapM V Unit) = flagStore c k v := by
  change setItemRef c k v = _
  simp only [setItemRef, readItemRef, flagStore, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun xs => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyIndexError?]
  by_cases h : FlagInside xs k
  · have h' := h
    simp only [FlagInside] at h'
    simp only [h', h, and_self, ↓reduceIte, pure_bind]
    refine congrArg (writeRef c) ?_
    simp only [pySetItem, PySetItem.setItem, flagSpot, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hk : k < 0 <;> simp only [hk, ↓reduceIte] <;> try simp only [false_or]
    all_goals split <;> first | omega | rfl | rw [Int.add_comm]
  · have h' := h
    simp only [FlagInside] at h'
    simp only [h', h, ↓reduceIte]; rfl

theorem pyGetItem_flag (xs : List Bool) (k : Int) (h : FlagInside xs k) : pyGetItem xs k = flagNth xs k := by
  change pyListGetItem xs k = _
  simp only [flagNth, h, ↓reduceIte, flagSpot]
  simp only [FlagInside] at h
  simp only [pyListGetItem, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hk : k < 0 <;> simp only [hk, ↓reduceIte, false_or] <;> (split_ifs <;> try omega) <;> try rfl
  · rw [Int.add_comm]; cases xs[(k + xs.length).toNat]? <;> rfl

theorem flagItemM_eq [Storable V (List Bool)] (r : Ref (List Bool)) (k : Int) :
    (getItemM r k : HeapM V Bool) = readRef r >>= fun c => if FlagInside c k then pure (flagNth c k) else throw (indexErrorAt k) := by
  change getItemRef r k = _
  simp only [getItemRef, readItemRef, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun c => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyIndexError?]
  by_cases h : FlagInside c k
  · have h' := h
    simp only [FlagInside] at h'
    simp [h', h, pyGetItem_flag c k h]
  · have h' := h
    simp only [FlagInside] at h'
    simp only [h', h, ↓reduceIte]; rfl

theorem flagPopM_eq [Storable V (List Bool)] (c : Ref (List Bool)) (k : Int) :
    (popItemM c k : HeapM V Bool) = readRef c >>= fun xs => if FlagInside xs k then
      writeRef c (xs.eraseIdx (flagSpot xs k)) >>= fun _ => pure (flagNth xs k) else throw (flagPopError xs k) := by
  change popItemRef c k = _
  simp only [popItemRef, readItemRef, bind_assoc]
  refine congrArg (Bind.bind _) (funext fun xs => ?_)
  simp only [pyItemError?, PyItemError.itemError?, pyIndexError?]
  by_cases h : FlagInside xs k
  · have h' := h
    simp only [FlagInside] at h'
    simp only [h', h, and_self, ↓reduceIte, pure_bind, pyGetItem_flag xs k h]
    refine congrArg (· >>= _) (congrArg (writeRef c) ?_)
    simp only [pyDelItem, PyDelItem.delItem, flagSpot, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hk : k < 0 <;> simp only [hk, ↓reduceIte] <;> split <;> first | omega | rfl | rw [Int.add_comm]
  · have h' := h
    simp only [FlagInside] at h'
    simp only [h', h, ↓reduceIte, flagPopError]; rfl

theorem pyIter_flags (xs : List Bool) : pyIter xs = xs := rfl
theorem flagSizeM_eq [Storable V (List Bool)] (r : Ref (List Bool)) :
    (iterSizeM r : HeapM V Nat) = readRef r >>= fun xs => pure xs.length := rfl
theorem flagStepM_eq [Storable V (List Bool)] (r : Ref (List Bool)) (s n : Nat) :
    (iterStepM r s n : HeapM V (Option Bool)) = readRef r >>= fun xs => pure xs[n]? := rfl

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

theorem floor_pos (a b : Int) (h : 0 < b) : pyFloorDiv a b = a / b := by
  rw [fdiv_eq a b (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]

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
theorem shiftRight_pos (a n : Int) : pyShiftRight a n = a / 2 ^ n.toNat := by
  rw [shiftRight_eq, Int.fdiv_eq_ediv_of_nonneg _ (Int.pow_nonneg (by omega))]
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

theorem pyRange_stepped (a b s : Int) (h : s ≠ 0) : pyRange b a s = stepped a b s := by
  have go (f : Int → Int) (n t : Nat) :
      (List.map f do let k ← List.range' 0 n t; pure (k : Int)) = (List.range n).map fun k : Nat => f ((k : Int) * t) := by
    have e : (do let k ← List.range' 0 n t; pure (k : Int)) = (List.range' 0 n t).map fun k : Nat => (k : Int) :=
      List.map_eq_flatMap.symm
    rw [e]
    exact List.ext_getElem (by simp) fun i _ _ => by simp [Int.mul_comm]
  by_cases p : 0 < s
  · simp only [pyRange, stepped, stepCount, p, ↓reduceIte]
    rw [go fun i => a + i]
    simp only [show ((s.toNat : Nat) : Int) = s by omega]
  · have q : s < 0 := by omega
    simp only [pyRange, stepped, stepCount, p, q, ↓reduceIte]
    rw [go fun i => a - i]
    simp only [show (((-s).toNat : Nat) : Int) = -s by omega, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_neg]

/-- `range(0, n)` and `range(n)` are emitted as one text. -/
theorem stepped_counted (n : Int) : stepped 0 n 1 = counted n := by simp [stepped, stepCount, counted]

theorem pyRangeM_eq (a b s : Int) :
    (pyRangeM b a s : HeapM V (List Int)) = if s = 0 then throw stepError else pure (stepped a b s) := by
  by_cases h : s = 0
  · subst h; rfl
  · simp only [pyRangeM, beq_iff_eq, h, ↓reduceIte, orRaiseM, pyRange_stepped a b s h]

theorem pyEnumerate_eq : ∀ (xs : List Int) (n : Int), pyEnumerate xs n = numberedFrom n xs
  | [], _ => rfl
  | x :: xs, n => congrArg ((n, x) :: ·) (pyEnumerate_eq xs (n + 1))

theorem pyIter_pairs (xs : List (Int × Int)) : pyIter xs = xs := rfl

theorem iterMapM_eq {α β : Type} (f : α → β) (m : HeapM V (Option α)) : (iterMapM f m : HeapM V (Option β)) = m >>= fun x => pure (x.map f) := rfl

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
/-- An equality as a value, where a branch has decided it. -/
theorem beq_off {a b : Int} (h : ¬a = b) : (a == b) = false := beq_eq_false_iff_ne.2 h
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

/-- A `while` that is a value, as an action. In `Id` a loop without end would be any value, so `less` says that it ends. -/
theorem lift_while {σ : Type} (μ : σ → Int) (s : σ) (f : Unit → σ → Id (ForInStep σ))
    (less : ∀ s s', Id.run (f () s) = .yield s' → 0 ≤ μ s ∧ μ s' < μ s) :
    (pure (Id.run (forIn Lean.Loop.mk s f)) : HeapM V σ) = forIn Lean.Loop.mk s fun a s => pure (Id.run (f a s)) := by
  suffices ∀ (n : Nat) s, (μ s + 1).toNat ≤ n →
      (pure (Id.run (Lean.Loop.forIn Lean.Loop.mk s f)) : HeapM V σ) = Lean.Loop.forIn Lean.Loop.mk s fun a s => pure (Id.run (f a s)) from
    this _ s (Nat.le_refl _)
  have := Calls.instMonadTailHeapM (V := V)
  have step (s : σ) (next : ∀ s', Id.run (f () s) = .yield s' →
      (pure (Id.run (Lean.Loop.forIn Lean.Loop.mk s' f)) : HeapM V σ) = Lean.Loop.forIn Lean.Loop.mk s' fun a s => pure (Id.run (f a s))) :
      (pure (Id.run (Lean.Loop.forIn Lean.Loop.mk s f)) : HeapM V σ) = Lean.Loop.forIn Lean.Loop.mk s fun a s => pure (Id.run (f a s)) := by
    rw [Lean.Loop.forIn_eq_of_monadTail, Lean.Loop.forIn_eq_of_monadTail (m := HeapM V), lift_bind]
    simp only [pure_bind]
    cases h : Id.run (f () s) with
    | done s' => rfl
    | yield s' => exact next s' h
  intro n
  induction n with
  | zero => exact fun s le => step s fun s' h => absurd (less s s' h) (by omega)
  | succ n ih => exact fun s le => step s fun s' h => ih s' (by have := less s s' h; omega)

end

/-- That a turn of a loop comes nearer to its end, for `lift_while`: on each of its paths. -/
macro "while_ends" : tactic => `(tactic| (
  intro s s' h
  simp only [bind, pure, Id.run, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int, shiftRight_pos, Int.reduceToNat, Int.reducePow, floor_pos, Int.reduceLT] at h
  (repeat' split at h) <;> first
    | contradiction
    | (injection h with h; subst h
       first
         | omega
         | (simp only [Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int, shiftRight_pos, Int.reduceToNat, Int.reducePow, floor_pos, Int.reduceLT, Bool.and_eq_true,
              decide_eq_true_eq] at *
            omega))))

open Lean in
/-- The comparisons of integers that must hold, as `(lo, hi)`. -/
private partial def parts (c : Lean.Expr) : Array (Lean.Expr × Lean.Expr) :=
  match c.getAppFnArgs with
  | (``GT.gt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b]) => #[(b, a)]
  | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) => #[(a, b)]
  | (``Eq, #[_, a, _]) => parts a
  | (``and, #[a, b]) | (``And, #[a, b]) => parts a ++ parts b
  | (``Decidable.decide, #[p, _]) => parts p
  | _ => #[]

open Lean Meta Simp in
/-- `lift_while`, with `hi - lo` for a part `lo < hi` or `lo ≤ hi` of the test. -/
simproc_decl liftWhile (Pure.pure (Id.run (forIn Lean.Loop.mk _ _))) := fun e => do
  let some V := (← whnfR (← inferType e)).getAppArgs[0]? | return .continue
  let loop := e.appArg!.appArg!
  let f := loop.appArg!
  let s := loop.appFn!.appArg!
  let σ ← inferType s
  let pairs ← lambdaTelescope f.headBeta fun xs body => do
    let #[_, s] := xs | return #[]
    let some c := body.find? (·.isAppOfArity ``ite 5) | return #[]
    let mut out := #[]
    for (lo, hi) in parts (c.getArg! 1) do
      if lo.hasLooseBVars || hi.hasLooseBVars then continue
      out := out.push (← mkLambdaFVars #[s] (← mkAppM ``HSub.hSub #[hi, lo]))
    return out
  for μ in pairs do
    let less ← withLocalDeclD `s σ fun s => withLocalDeclD `s' σ fun s' => do
      let h ← mkEq (← mkAppM ``Id.run #[(mkApp2 f (mkConst ``Unit.unit) s).headBeta]) (← mkAppM ``ForInStep.yield #[s'])
      let int := mkConst ``Int
      let at_ (s : Lean.Expr) := (mkApp μ s).headBeta
      let le := mkApp4 (mkConst ``LE.le [.zero]) int (mkConst ``Int.instLEInt) (mkIntLit 0) (at_ s)
      let lt := mkApp4 (mkConst ``LT.lt [.zero]) int (mkConst ``Int.instLTInt) (at_ s') (at_ s)
      mkForallFVars #[s, s'] (← mkArrow h (mkAnd le lt))
    let goal ← mkFreshExprSyntheticOpaqueMVar less
    let saved ← Meta.saveState
    let done ← try
        let stx ← `(tactic| while_ends)
        let rest ← (Elab.Term.withoutErrToSorry <| Elab.Term.withSynthesize <| Elab.Tactic.run goal.mvarId! <|
          Elab.Tactic.withoutRecover <| Elab.Tactic.evalTactic stx).run'
        pure (rest.isEmpty && !(← instantiateMVars goal).hasSorry)
      catch _ => pure false
    unless done do saved.restore
    if done then
      let proof := mkAppN (mkConst ``lift_while) #[V, σ, μ, s, f, ← instantiateMVars goal]
      let some (_, _, right) := (← instantiateMVars (← inferType proof)).eq? | return .continue
      return .visit { expr := right, proof? := proof }
  return .continue
/-- First, for a function that is emitted as a value. -/
macro "blocks_lift" : tactic => `(tactic| simp (maxSteps := 2000000) only [dite_eq_ite, Lists.pyRange_counted, lift_bind,
  lift_ite, lift_forIn, liftWhile, Id.run_pure])

/-- The branches, before `blocks_simp`: the instance in `decide (pyLen xs < n)` still speaks of `pyLen` when
the rest is rewritten. -/
macro "blocks_truth" : tactic => `(tactic| simp (maxSteps := 2000000) only [dite_eq_ite, value_and, value_or, ite_and, ite_or, ite_eq_false,
  pure_and, pure_or, pure_decide, pure_beq, pure_not, bne, truthy_bool, Bool.not_and, Bool.not_or, Bool.not_not, ite_not, Bool.not_eq_true',
  decide_eq_true_eq, beq_iff_eq, bind_assoc, pure_bind, Lists.ite_bind, Lists.throw_bind, pure_ite, Bool.true_eq_false,
  Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])

/-- One normal form for both sides; `*` has what is known of the functions that are called. -/
macro "blocks_simp" : tactic => `(tactic| simp (maxSteps := 2000000) only [Fn.meaning, Block.run, looped, loopedElse, loopedOut, loopedElseOut, leave, result, Res.same, Term.runRes, Option.elim_none, Option.elim_some, Source.over, store, takeOut, setItemM_eq, flagStore, flagStoreM_eq, flagItemM_eq, flagPopM_eq, pyIter_flags, flagSizeM_eq, flagStepM_eq, flagRef_mk, removeM_eq, popItemM_eq, floorDivM_eq,
  Bits.and_eq, Bits.or_eq, Bits.xor_eq, Bits.Op.eval, shiftLeft_eq, shiftRight_eq, pow_eq, Int.reduceToNat, Int.reducePow, Nat.reducePow,
  modM_eq, fdiv_eq, fmod_eq, not_false_eq_true, Calls.iterSizeM_eq, Calls.iterStepM_eq, iterMapM_eq, Option.map_id', Lists.pyRange_counted, pyRange_stepped, stepped_counted, pyRangeM_eq, pyEnumerate_eq, pyIter_pairs, Lists.pyIter_list,
  save, load, saveT, loadT, more, Prod.mk.eta, Term.runInt, Term.runRef, Term.runBool, Term.runLinks, Term.runArgs, Term.runInts, flag_same, argRows,
  Lists.argInts, Lists.argRefs, Op.eval, Rel.test, Env.set_apply, Lists.REnv.set, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
  OfNat.zero_ne_ofNat, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, zero_ne_one, one_ne_zero, Int.reduceEq, Int.reduceNeg,
  ↓reduceIte, ↓reduceDIte, List.getElem?_cons_zero, List.getElem?_cons_succ, readRefM_eq, modifyRefM_eq, listRefAtM_eq,
  Lists.allocM_eq,  Lists.getItemM_eq, Lists.throw_bind, pyLen_list, pyAppend_eq, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int,
  bind_assoc, pure_bind, bind_pure, bind_pure_unit, Lists.ite_bind, pure_ite, dite_eq_ite, value_and, value_or, ite_and, ite_or, ite_eq_false,
  pure_and, pure_or, pure_decide, pure_beq, pure_not, bne, truthy_bool, decide_true, decide_false, Bool.not_and, Bool.not_or,
  Bool.not_not, ite_not, Calls.toString_text, decide_eq_true_eq, beq_iff_eq, ne_eq, Bool.not_eq_true', Bool.true_eq_false,
  Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
  Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.not_eq_eq_eq_not, beq_self_eq_true, beq_off, *])

end PastaLean.Strict.Blocks
