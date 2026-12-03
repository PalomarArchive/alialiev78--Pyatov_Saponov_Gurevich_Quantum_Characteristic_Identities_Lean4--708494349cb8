module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Duplicate
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The standard quantum Levi-Civita tensor

We use the braid operator whose diagonal correction on an ascending pair is
`q - q⁻¹`. In these conventions the coordinate on a permutation word is
`(-q)` to the number of inversions; the ascending coordinate is 1.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {ι K : Type*} [LinearOrder ι]

/-- The number of strictly decreasing pairs of positions in a word. -/
def inversionNumber : List ι → Nat
  | [] => 0
  | a :: tail => tail.countP (fun b => decide (b < a)) + inversionNumber tail

theorem inversionNumber_eq_zero_of_pairwise {word : List ι}
    (h : word.Pairwise (· < ·)) : inversionNumber word = 0 := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    have hn : tail.countP (fun b => decide (b < a)) = 0 := by
      exact List.countP_eq_zero.mpr fun b hb => by simpa using not_lt_of_gt (ha b hb)
    rw [inversionNumber, hn, ih ht]

/-- Reversing an ascending adjacent pair inserts precisely one inversion. -/
theorem inversionNumber_swap_adjacent (pre tail : List ι) {a b : ι} (hab : a < b) :
    inversionNumber (pre ++ b :: a :: tail) =
      inversionNumber (pre ++ a :: b :: tail) + 1 := by
  induction pre with
  | nil =>
    simp only [List.nil_append, inversionNumber, List.countP_cons, hab, decide_true,
      not_lt_of_gt hab, decide_false, ite_true, ite_false, Bool.false_eq_true]
    omega
  | cons c pre ih =>
    have hp := (List.Perm.swap a b tail).append_left pre
    simp only [List.cons_append, inversionNumber, hp.countP_eq (fun d => decide (d < c)), ih]
    omega

/-- Coordinates of the normalized, standard quantum alternating tensor. -/
def quantumEpsilon [Ring K] (q : K) (word : List ι) : K :=
  if word.Nodup then (-q) ^ inversionNumber word else 0

variable [Field K]

theorem quantumEpsilon_swap_adjacent (q : K) (pre tail : List ι) {a b : ι} (hab : a < b) :
    quantumEpsilon q (pre ++ b :: a :: tail) =
      (-q) * quantumEpsilon q (pre ++ a :: b :: tail) := by
  have hp := (List.Perm.swap a b tail).append_left pre
  by_cases h : (pre ++ a :: b :: tail).Nodup
  · rw [quantumEpsilon, quantumEpsilon, ite_eq_left (hp.nodup_iff.mpr h), ite_eq_left h,
      inversionNumber_swap_adjacent pre tail hab, pow_succ, mul_comm]
  · simp [quantumEpsilon, h, mt hp.nodup_iff.mp h]

theorem quantumEpsilon_finRange (q : K) (n : Nat) :
    quantumEpsilon q (List.finRange n) = 1 := by
  rw [quantumEpsilon, ite_eq_left (List.nodup_finRange n),
    inversionNumber_eq_zero_of_pairwise (List.sortedLT_finRange n).pairwise, pow_zero]

/-- Coordinate conditions on the degree-`n` slice of words. -/
structure WordAlternating (q : K) (n : Nat) (f : List ι → K) : Prop where
  swap_lt (pre tail : List ι) {a b : ι} (hab : a < b)
      (hlen : (pre ++ a :: b :: tail).length = n) :
    f (pre ++ b :: a :: tail) = (-q) * f (pre ++ a :: b :: tail)
  diagonal (pre tail : List ι) (a : ι) (hlen : (pre ++ a :: a :: tail).length = n) :
    f (pre ++ a :: a :: tail) = 0

theorem quantumEpsilon_wordAlternating (q : K) (n : Nat) :
    WordAlternating q n (quantumEpsilon (ι := ι) q) where
  swap_lt := by
    intro pre tail a b hab _
    exact quantumEpsilon_swap_adjacent q pre tail hab
  diagonal pre tail a _ := by
    have hn : ¬(pre ++ a :: a :: tail).Nodup := by
      intro h
      simpa using (List.nodup_append.mp h).2.1
    simp [quantumEpsilon, hn]

/-- Applying the standard braid operator at the displayed pair of positions,
expressed in coordinates. -/
def standardPairAction (q : K) (f : List ι → K) (pre tail : List ι) (a b : ι) : K :=
  if a = b then q * f (pre ++ a :: b :: tail)
  else if a < b then f (pre ++ b :: a :: tail) + (q - q⁻¹) * f (pre ++ a :: b :: tail)
  else f (pre ++ b :: a :: tail)

/-- Equation (2.5) in the standard word coordinates. -/
def WordSignEigenvector (q : K) (n : Nat) (f : List ι → K) : Prop :=
  ∀ (pre tail : List ι) (a b : ι), (pre ++ a :: b :: tail).length = n →
    standardPairAction q f pre tail a b = (-q⁻¹) * f (pre ++ a :: b :: tail)

theorem WordAlternating.signEigenvector {q : K} {n : Nat} {f : List ι → K}
    (h : WordAlternating q n f) (hq : q ≠ 0) : WordSignEigenvector q n f := by
  intro pre tail a b hlen
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [standardPairAction, ite_eq_right hab.ne, ite_eq_left hab, h.swap_lt pre tail hab hlen]
    ring
  · simp [standardPairAction, h.diagonal pre tail a hlen]
  · rw [standardPairAction, ite_eq_right hba.ne.symm, ite_eq_right (not_lt_of_gt hba)]
    have hlen' : (pre ++ b :: a :: tail).length = n := by
      simpa only [List.length_append, List.length_cons] using hlen
    rw [h.swap_lt pre tail hba hlen', ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hq, one_mul]

theorem WordSignEigenvector.wordAlternating {q : K} {n : Nat} {f : List ι → K}
    (h : WordSignEigenvector q n f) (hdiag : q + q⁻¹ ≠ 0) : WordAlternating q n f where
  swap_lt := by
    intro pre tail a b hab hlen
    have he := h pre tail a b hlen
    rw [standardPairAction, ite_eq_right hab.ne, ite_eq_left hab] at he
    linear_combination he
  diagonal pre tail a hlen := by
    apply (mul_eq_zero.mp ?_).resolve_left hdiag
    have he := h pre tail a a hlen
    simp [standardPairAction] at he
    linear_combination he

private theorem exists_permutation_scaling {q : K} (hq : q ≠ 0) {n : Nat}
    {left right : List ι} (h : left.Perm right) (pre : List ι)
    (hlen : (pre ++ left).length = n) :
    ∃ c : K, c ≠ 0 ∧ ∀ f : List ι → K, WordAlternating q n f →
      f (pre ++ left) = c * f (pre ++ right) := by
  induction h generalizing pre with
  | nil =>
    exact ⟨1, one_ne_zero, by simp⟩
  | @cons a lhs rhs h ih =>
    have hlen' : ((pre ++ [a]) ++ lhs).length = n := by
      simpa only [List.append_assoc, List.singleton_append] using hlen
    obtain ⟨c, hc, eq⟩ := ih (pre ++ [a]) hlen'
    exact ⟨c, hc, fun f hf => by
      simpa only [List.append_assoc, List.singleton_append] using eq f hf⟩
  | swap a b tail =>
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hlen' : (pre ++ a :: b :: tail).length = n := by
        simpa only [List.length_append, List.length_cons] using hlen
      exact ⟨-q, neg_ne_zero.mpr hq, fun f hf => hf.swap_lt pre tail hab hlen'⟩
    · exact ⟨1, one_ne_zero, by simp⟩
    · refine ⟨(-q)⁻¹, inv_ne_zero (neg_ne_zero.mpr hq), fun f hf => ?_⟩
      rw [hf.swap_lt pre tail hba hlen, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hq),
        one_mul]
  | @trans lhs mid rhs hleft hright ihleft ihright =>
    have hlen' : (pre ++ mid).length = n := by
      simpa only [List.length_append, ← hleft.length_eq] using hlen
    obtain ⟨a, ha, eqa⟩ := ihleft pre hlen
    obtain ⟨b, hb, eqb⟩ := ihright pre hlen'
    exact ⟨a * b, mul_ne_zero ha hb, fun f hf => by rw [eqa f hf, eqb f hf, mul_assoc]⟩

omit [LinearOrder ι] in
private theorem duplicate_adjacent_of_permutation {a : ι} {word : List ι}
    (h : word.Duplicate a) : ∃ tail, word.Perm (a :: a :: tail) := by
  induction h with
  | cons_mem h =>
    obtain ⟨pre, tail, rfl⟩ := List.mem_iff_append.mp h
    exact ⟨pre ++ tail, List.perm_middle.cons a⟩
  | @cons_duplicate b word _ ih =>
    obtain ⟨tail, ht⟩ := ih
    refine ⟨b :: tail, (ht.cons b).trans ?_⟩
    exact (List.Perm.swap a b (a :: tail)).trans ((List.Perm.swap a b tail).cons a)

theorem WordAlternating.zero_of_not_nodup {q : K} {n : Nat} {f : List ι → K}
    (hf : WordAlternating q n f) (hq : q ≠ 0) {word : List ι} (h : ¬word.Nodup)
    (hlen : word.length = n) : f word = 0 := by
  obtain ⟨a, ha⟩ := List.exists_duplicate_iff_not_nodup.mpr h
  obtain ⟨tail, hp⟩ := duplicate_adjacent_of_permutation ha
  obtain ⟨c, _, hc⟩ := exists_permutation_scaling hq hp [] (by simpa using hlen)
  have he : f (a :: a :: tail) = 0 := hf.diagonal [] tail a (hp.length_eq.symm.trans hlen)
  simpa [he] using hc f hf

/-- Equation (2.5) holds for the normalized tensor on every degree slice. -/
theorem quantumEpsilon_signEigenvector {q : K} (hq : q ≠ 0) (n : Nat) :
    WordSignEigenvector q n (quantumEpsilon (ι := ι) q) :=
  (quantumEpsilon_wordAlternating q n).signEigenvector hq

theorem perm_finRange_of_nodup {n : Nat} {word : List (Fin n)} (hn : word.Nodup)
    (hlen : word.length = n) : word.Perm (List.finRange n) := by
  have hfull : word.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hn).trans
      (hlen.trans (Fintype.card_fin n).symm))
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange n)).mpr
  intro a
  rw [← List.mem_toFinset, hfull]
  simp

/-- The degree-`n` sign eigenspace for `n` standard colors is generated by the
quantum Levi-Civita tensor. Its scalar is the coordinate on the ascending word. -/
theorem standard_top_sign_coordinate {q : K} {n : Nat} {f : List (Fin n) → K}
    (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) (hf : WordSignEigenvector q n f)
    {word : List (Fin n)} (hlen : word.length = n) :
    f word = quantumEpsilon q word * f (List.finRange n) := by
  have hAlt := hf.wordAlternating hdiag
  by_cases hn : word.Nodup
  · have hp := perm_finRange_of_nodup hn hlen
    obtain ⟨c, _, he⟩ := exists_permutation_scaling hq hp [] (by simpa using hlen)
    have hc : quantumEpsilon q word = c := by
      simpa [quantumEpsilon_finRange] using he (quantumEpsilon q) (quantumEpsilon_wordAlternating q n)
    simpa [hc] using he f hAlt
  · rw [hAlt.zero_of_not_nodup hq hn hlen, quantumEpsilon, ite_eq_right hn, zero_mul]

/-- The standard sign eigenspace in degree `n+1` is zero. -/
theorem standard_next_sign_coordinate_zero {q : K} {n : Nat} {f : List (Fin n) → K}
    (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) (hf : WordSignEigenvector q (n + 1) f)
    {word : List (Fin n)} (hlen : word.length = n + 1) : f word = 0 := by
  apply (hf.wordAlternating hdiag).zero_of_not_nodup hq _ hlen
  intro hn
  have hle := (List.toFinset_card_of_nodup hn).symm.trans_le word.toFinset.card_le_univ
  rw [hlen, Fintype.card_fin] at hle
  omega

open scoped BigOperators

omit [LinearOrder ι] in
private theorem perm_of_mem_insertions (a : ι) {word inserted : List ι}
    (h : inserted ∈ word.permutations'Aux a) : inserted.Perm (a :: word) := by
  induction word generalizing inserted with
  | nil => simpa using h
  | cons b word ih =>
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at h
    obtain rfl | ⟨w, hw, rfl⟩ := h
    · exact List.Perm.refl _
    · exact ((ih hw).cons b).trans (List.Perm.swap a b word)

private theorem sum_insertions_inversionWeight (r : K) (a : ι) (word : List ι)
    (ha : ∀ b ∈ word, a < b) :
    ((word.permutations'Aux a).map (fun w => r ^ inversionNumber w)).sum =
      r ^ inversionNumber word * (∑ j ∈ Finset.range (word.length + 1), r ^ j) := by
  induction word with
  | nil => simp [List.permutations'Aux, inversionNumber]
  | cons b word ih =>
    have hab : a < b := ha b List.mem_cons_self
    have ht : ∀ c ∈ word, a < c := fun c hc => ha c (List.mem_cons_of_mem b hc)
    have hzero : (b :: word).countP (fun c => decide (c < a)) = 0 :=
      List.countP_eq_zero.mpr fun c hc => by simpa using not_lt_of_gt (ha c hc)
    let k := word.countP (fun c => decide (c < b))
    have hmap :
        (((word.permutations'Aux a).map (List.cons b)).map
            (fun w => r ^ inversionNumber w)).sum =
          r ^ (k + 1) * ((word.permutations'Aux a).map (fun w => r ^ inversionNumber w)).sum := by
      rw [List.map_map, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
      have hp := (perm_of_mem_insertions a hw).countP_eq (fun c => decide (c < b))
      have hc : w.countP (fun c => decide (c < b)) = k + 1 := by
        simpa [List.countP_cons, hab, k] using hp
      simp [inversionNumber, hc, pow_add]
    rw [List.permutations'Aux, List.map_cons, List.sum_cons, hmap, ih ht,
      inversionNumber, hzero, zero_add, List.length_cons,
      Finset.sum_range_succ' (f := fun j => r ^ j) (n := word.length + 1)]
    change r ^ (k + inversionNumber word) + r ^ (k + 1) *
        (r ^ inversionNumber word * _) = r ^ (k + inversionNumber word) * _
    simp only [pow_add, pow_succ, ← Finset.sum_mul, pow_zero]
    ring

omit [LinearOrder ι] in
private theorem sum_map_flatMap' {β : Type*} (f : ι → List β) (g : β → K) (xs : List ι) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem sum_permutations_inversionWeight_of_pairwise (r : K) (word : List ι)
    (h : word.Pairwise (· < ·)) :
    (word.permutations'.map (fun w => r ^ inversionNumber w)).sum =
      ∏ i ∈ Finset.range word.length, ∑ j ∈ Finset.range (i + 1), r ^ j := by
  induction word with
  | nil => simp [List.permutations', inversionNumber]
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
    simp only [List.permutations', List.length_cons, Finset.prod_range_succ]
    rw [sum_map_flatMap', ← ih ht, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    have hp := List.mem_permutations'.mp hw
    rw [sum_insertions_inversionWeight r a w (fun b hb => ha b (hp.mem_iff.mp hb)),
      hp.length_eq]

/-- Equation (2.5)'s normalized tensor has squared coefficient sum equal to
the product of the geometric (q^2)-integers. This is the Laurent-polynomial
form of (q^{n(n-1)/2}[n]_q!). -/
theorem quantumEpsilon_squared_sum (q : K) (n : Nat) :
    ((List.finRange n).permutations'.map (fun w => (quantumEpsilon q w) ^ 2)).sum =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (q ^ 2) ^ j := by
  have hmap : ((List.finRange n).permutations'.map (fun w => (quantumEpsilon q w) ^ 2)) =
      ((List.finRange n).permutations'.map (fun w => (q ^ 2) ^ inversionNumber w)) := by
    refine List.map_congr_left fun w hw => ?_
    have hw' := (List.mem_permutations'.mp hw).nodup_iff.mpr (List.nodup_finRange n)
    rw [quantumEpsilon, ite_eq_left hw', ← pow_mul, Nat.mul_comm, pow_mul, neg_sq]
  rw [hmap]
  simpa only [List.length_finRange] using sum_permutations_inversionWeight_of_pairwise
    (q ^ 2) (List.finRange n) (List.sortedLT_finRange n).pairwise

end QuantumCharacteristicIdentities
