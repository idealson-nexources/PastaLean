import PastaLean.PyAPI.Operators
import Mathlib.Data.Int.Bitwise

/-! `&`, `|` and `^` of the runtime are the operations of `Int` on two's complements without an end, for integers of any size. -/

set_option autoImplicit false

namespace PastaLean.Strict.Bits

def neg : Int → Bool
  | .ofNat _ => false
  | .negSucc _ => true

/-- The bits that are not the sign. -/
def size : Int → Nat
  | .ofNat n => n
  | .negSucc n => n

theorem beyond {x : Int} {k i : Nat} (h : size x < 2 ^ k) (hi : k ≤ i) : x.testBit i = neg x := by
  have := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) hi))
  cases x <;> simp_all [size, neg, Int.testBit]

theorem size_lt {x : Int} {k : Nat} (h : ∀ i, k ≤ i → x.testBit i = neg x) : size x < 2 ^ k := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  have := h i hi
  cases x <;> simp_all [size, neg, Int.testBit]

def code (w : Nat) (x : Int) : Nat := (x % 2 ^ w).toNat

theorem code_nat {w n : Nat} (h : n < 2 ^ w) : code w (Int.ofNat n) = n := by
  unfold code
  rw [Int.ofNat_eq_natCast, Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  rfl

theorem code_neg {w n : Nat} (h : n < 2 ^ w) : code w (.negSucc n) = 2 ^ w - (n + 1) := by
  have e : (Int.negSucc n) % 2 ^ w = ((2 ^ w - (n + 1) : Nat) : Int) := by
    rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;>
      have : (n : Int) < 2 ^ w := by exact_mod_cast h
    all_goals push_cast [Nat.cast_sub (Nat.succ_le_of_lt h)]; omega
  rw [code, e]
  rfl

theorem testBit_code {w : Nat} {x : Int} (h : size x < 2 ^ w) (i : Nat) : (code w x).testBit i = (decide (i < w) && x.testBit i) := by
  cases x with
  | ofNat n =>
    rw [code_nat (by exact h)]
    by_cases hi : i < w
    · simp [hi, Int.testBit]
    · simpa [hi, Int.testBit] using Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show n < 2 ^ w from h) (Nat.pow_le_pow_right (by omega) (by omega)))
  | negSucc n => rw [code_neg (by exact h), Nat.testBit_two_pow_sub_succ (by exact h)]; rfl

/-- The signed integer that `w + 1` bits say. -/
theorem decode {w : Nat} {x : Int} (h : size x < 2 ^ w) :
    (if code (w + 1) x ≥ 2 ^ w then (code (w + 1) x : Int) - 2 ^ (w + 1) else code (w + 1) x) = x := by
  have two : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  cases x with
  | ofNat n =>
    rw [code_nat (by simp only [size] at h; omega)]
    simp only [size] at h
    rw [ite_eq_right (by omega)]; rfl
  | negSucc n =>
    simp only [size] at h
    rw [code_neg (by omega), ite_eq_left (by omega), Int.negSucc_eq]
    push_cast [Nat.cast_sub (show n + 1 ≤ 2 ^ (w + 1) by omega)]; ring

theorem size_fits (x : Int) {n : Nat} (h : x.natAbs ≤ n) : size x < 2 ^ (n.log2 + 1) := by
  have := h.trans_lt Nat.lt_log2_self
  cases x <;> simp only [size, Int.natAbs] at * <;> omega

/-- The runtime computes on enough bits, whatever the integers are. -/
theorem twosComp_eq {f : Nat → Nat → Nat} {g : Bool → Bool → Bool} {o : Int → Int → Int}
    (hf : ∀ m n i, (f m n).testBit i = g (m.testBit i) (n.testBit i)) (ho : ∀ a b i, (o a b).testBit i = g (a.testBit i) (b.testBit i))
    (sign : ∀ a b, neg (o a b) = g (neg a) (neg b)) (zero : g false false = false) (a b : Int) : pyTwosComp f a b = o a b := by
  set k := (max a.natAbs b.natAbs).log2 + 1
  have ha : size a < 2 ^ k := size_fits a (le_max_left ..)
  have hb : size b < 2 ^ k := size_fits b (le_max_right ..)
  have small : size (o a b) < 2 ^ k := size_lt fun i hi => by rw [ho, sign, beyond ha hi, beyond hb hi]
  have grow {n : Nat} (h : n < 2 ^ k) : n < 2 ^ (k + 1) := h.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have same : f (code (k + 1) a) (code (k + 1) b) = code (k + 1) (o a b) := Nat.eq_of_testBit_eq fun i => by
    rw [hf, testBit_code (grow ha), testBit_code (grow hb), testBit_code (grow small), ho]
    cases decide (i < k + 1) <;> simp [zero]
  have := decode small
  rw [← same] at this
  exact this

inductive Op | and | or | xor
  deriving Repr, DecidableEq, Inhabited

def Op.eval : Op → Int → Int → Int
  | .and => Int.land | .or => Int.lor | .xor => Int.xor

theorem and_eq (a b : Int) : pyBitAnd a b = Int.land a b :=
  twosComp_eq Nat.testBit_and Int.testBit_land (by rintro (_ | _) (_ | _) <;> rfl) rfl a b
theorem or_eq (a b : Int) : pyBitOr a b = Int.lor a b :=
  twosComp_eq Nat.testBit_or Int.testBit_lor (by rintro (_ | _) (_ | _) <;> rfl) rfl a b
theorem xor_eq (a b : Int) : pyBitXor a b = Int.xor a b :=
  twosComp_eq Nat.testBit_xor Int.testBit_lxor (by rintro (_ | _) (_ | _) <;> rfl) rfl a b

end PastaLean.Strict.Bits
