import PastaLean.PyVerify.Strict.Blocks

/-!
# The sum of a list, on the emitted text

What `for` is emitted as gives the sum, and ends: from a heap where `xs` leads to the list `l`, the run is said, result and heap.
`sum_items` is the loop over the list, `sum_range` the one over `range(n)`, for every `n`: past the end it stops with
the `IndexError` of Python. `sum_swing`: what a loop adds and the next one takes away leaves nothing, however large it was.
-/
set_option autoImplicit false

namespace PastaLean.Strict.Blocks
open Lists (Inside nth indexErrorAt counted)

section
variable {V : Type} [Storable V (List Int)] {H : Heap V} {xs : Ref (List Int)} {l : List Int}

omit [Storable V (List Int)] in
theorem adds (f : Int → Int) : ∀ (l : List Int) (s : Int),
    (forIn l s fun x s => pure (.yield (s + f x)) : HeapM V Int) = pure (s + (l.map f).sum)
  | [], s => by simp
  | x :: l, s => by simp only [List.forIn_cons, pure_bind, adds f l, List.map_cons, List.sum_cons, Int.add_assoc]

theorem sum_items (h : Cell H xs l) :
    runFrom (do
      let mut s : Int := (0 : Int)
      for x in (PastaLean.pyIter (← PastaLean.readRefM xs)) do
        s := s +ₚ x
      return s : HeapM V Int) H = (.ok l.sum, H) := by
  simp only [readRefM_eq, Lists.pyIter_list, Strict.pyAdd_int, bind_pure]
  rw [runFrom_bind (read_cell h)]
  have := adds (V := V) id l 0
  rw [List.map_id, Int.zero_add] at this
  exact congrArg (runFrom · H) this

theorem sum_swing (h : Cell H xs l) (k : Int) :
    runFrom (do
      let mut s : Int := (0 : Int)
      for x in (PastaLean.pyIter (← PastaLean.readRefM xs)) do
        s := s +ₚ (x *ₚ k)
      for x in (PastaLean.pyIter (← PastaLean.readRefM xs)) do
        s := s -ₚ (x *ₚ k)
      return s : HeapM V Int) H = (.ok 0, H) := by
  simp only [readRefM_eq, Lists.pyIter_list, Strict.pyAdd_int, Strict.pySub_int, Strict.pyMul_int, bind_pure, Int.sub_eq_add_neg]
  rw [runFrom_bind (read_cell h), adds (· * k), pure_bind, runFrom_bind (read_cell h), adds (fun x => -(x * k))]
  have : (l.map fun x => -(x * k)).sum = -(l.map (· * k)).sum := by
    clear h
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Int.neg_add]
  rw [this, Int.zero_add, Int.add_right_neg]; rfl

theorem sum_from (h : Cell H xs l) : ∀ (m k : Nat) (s : Int), k ≤ l.length →
    runFrom (forIn ((List.range' k m).map fun j : Nat => (j : Int)) s fun i s => (do
      let x ← getItemM xs i
      pure (.yield (s + x)) : HeapM V (ForInStep Int))) H =
    (if k + m ≤ l.length then .ok (s + ((l.drop k).take m).sum) else .error (indexErrorAt l.length), H)
  | 0, k, s, hk => by simp [hk]; rfl
  | m + 1, k, s, hk => by
    simp only [List.range'_succ, List.map_cons, List.forIn_cons, Lists.getItemM_eq, bind_assoc]
    rw [runFrom_bind (read_cell h)]
    by_cases e : k < l.length
    · have i : Inside l (k : Int) := by simp only [Inside]; omega
      have := sum_from h m (k + 1) (s + l[k]) e
      simp only [Lists.getItemM_eq, bind_assoc] at this
      simp only [i, ↓reduceIte, pure_bind]
      have v : nth l (k : Int) = l[k] := by
        have : ¬(k : Int) < 0 := by omega
        simp [nth, i, this, e]
      rw [v, this, List.drop_eq_getElem_cons e]
      simp only [List.take_succ_cons, List.sum_cons, Int.add_assoc, Nat.add_assoc, Nat.add_comm 1 m]
    · have i : ¬Inside l (k : Int) := by simp only [Inside]; omega
      have : ¬k + (m + 1) ≤ l.length := by omega
      obtain rfl : k = l.length := by omega
      simp only [i, this, ↓reduceIte, Lists.throw_bind]; rfl

theorem sum_range (h : Cell H xs l) (n : Int) :
    runFrom (do
      let mut s : Int := (0 : Int)
      for i in (PastaLean.pyRange n) do
        s := s +ₚ (← PastaLean.getItemM xs i)
      return s : HeapM V Int) H = (if n ≤ l.length then .ok (l.take n.toNat).sum else .error (indexErrorAt l.length), H) := by
  have := sum_from h n.toNat 0 0 (Nat.zero_le _)
  have e : 0 + n.toNat ≤ l.length ↔ n ≤ l.length := by omega
  simpa only [e, List.drop_zero, Int.zero_add, ← List.range_eq_range', ← pyRange_eq, Strict.pyAdd_int, bind_pure] using this
end

end PastaLean.Strict.Blocks
