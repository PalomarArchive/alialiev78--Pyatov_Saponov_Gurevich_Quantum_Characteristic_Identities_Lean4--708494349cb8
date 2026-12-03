module

public import QuantumCharacteristicIdentities.EpsilonNormalization
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# First-coordinate contractions of the standard quantum Levi-Civita tensor

A nonzero slice fixes the first coordinate and fills the tail with a permutation
of the remaining letters. Deleting the first coordinate isolates its inversions.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Relabeling a word by a strictly monotone map preserves every inversion. -/
theorem inversionNumber_map_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) : inversionNumber (w.map f) = inversionNumber w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [inversionNumber, List.countP_map, Function.comp_def, hf.lt_iff_lt, ih]

/-- A permutation word contains exactly `a.val` letters strictly below `a`. -/
theorem countP_ofFn_lt_of_nodup (f : Fin (n + 1) → Fin (n + 1))
    (h : (List.ofFn f).Nodup) (a : Fin (n+1)) :
    (List.ofFn f).countP (fun b => decide (b < a)) = a.val := by
  have hp := perm_finRange_of_nodup h List.length_ofFn
  rw [hp.countP_eq]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter fun b => decide (b < a))]
  rw [List.toFinset_filter]
  convert Fin.card_Iio a using 2
  ext b
  simp [Finset.mem_Iio]

/-- The first letter creates one inversion for each smaller remaining letter. -/
theorem tensorEpsilon_cons_avoid (q : K) (a : Fin (n+1)) (w : Fin n → Fin n) :
    tensorEpsilon q (Fin.cons a (a.succAbove ∘ w)) = (-q) ^ a.val * tensorEpsilon q w := by
  have hword : List.ofFn (Fin.cons a (a.succAbove ∘ w)) = a :: (List.ofFn w).map a.succAbove := by
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, List.ofFn_comp']
  unfold tensorEpsilon
  rw [hword]
  have ha : a ∉ (List.ofFn w).map a.succAbove := by
    simp [Fin.succAbove_ne]
  have hn : (a :: (List.ofFn w).map a.succAbove).Nodup ↔ (List.ofFn w).Nodup := by
    rw [List.nodup_cons, List.nodup_map_iff Fin.succAbove_right_injective]
    simp only [ha, not_false_eq_true, true_and]
  by_cases h : (List.ofFn w).Nodup
  · have hfull : (List.ofFn (Fin.cons a (a.succAbove ∘ w))).Nodup := by
      simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, List.ofFn_comp'] using hn.mpr h
    have hc := countP_ofFn_lt_of_nodup _ hfull a
    simp only [hword, List.countP_cons, lt_irrefl, decide_false, Bool.false_eq_true, ite_false, add_zero] at hc
    simp only [quantumEpsilon, h, hn.mpr h, ite_true, inversionNumber, hc,
      inversionNumber_map_strictMono (Fin.strictMono_succAbove a), pow_add]
  · simp only [quantumEpsilon, h, mt hn.mp h, ite_false, mul_zero]

/-- Every nonzero epsilon coordinate has distinct letters. -/
theorem tensorEpsilon_cons_ne_zero_imp_avoid (q : K) {a : Fin (n+1)} {w : Fin n → Fin (n+1)}
    (h : tensorEpsilon q (Fin.cons a w) ≠ 0) : ∀ j, w j ≠ a := by
  have hn : (List.ofFn (Fin.cons a w)).Nodup := by
    by_contra hcontra
    simp only [tensorEpsilon, quantumEpsilon, hcontra, ite_false, ne_eq, not_true_eq_false] at h
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.nodup_cons, List.mem_ofFn] at hn
  intro j hj
  exact hn.1 ⟨j, hj⟩

/-- Different first legs have disjoint support on the standard Levi-Civita tensor. -/
theorem tensorEpsilon_cons_mul_eq_zero_of_ne (q : K) {a b : Fin (n+1)} (hab : a ≠ b)
    (w : Fin n → Fin (n+1)) :
    tensorEpsilon q (Fin.cons a w) * tensorEpsilon q (Fin.cons b w) = 0 := by
  by_contra hc
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hc
  have hnak : (List.ofFn (Fin.cons a w)).Nodup := by
    by_contra hc
    simp only [tensorEpsilon, quantumEpsilon, hc, ite_false, ne_eq, not_true_eq_false] at ha
  have hp := perm_finRange_of_nodup hnak List.length_ofFn
  have hi : b ∈ List.ofFn (Fin.cons a w) := hp.mem_iff.mpr (List.mem_finRange _)
  simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.mem_cons] at hi
  rcases hi with he | he
  · exact hab he.symm
  · obtain ⟨j, hj⟩ := List.mem_ofFn.mp he
    exact tensorEpsilon_cons_ne_zero_imp_avoid q hb j hj

/-- Squared norm of the epsilon coordinates when the first letter is fixed. -/
theorem tensorEpsilon_cons_sq_sum (q : K) (a : Fin (n+1)) :
    (∑ w : Fin n → Fin (n+1), tensorEpsilon q (Fin.cons a w) ^ 2) =
      (q ^ 2) ^ a.val * tensorEpsilonSquaredNorm q n := by
  classical
  let S : Finset (Fin n → Fin (n+1)) := Finset.univ.filter (fun w => ∀ j, w j ≠ a)
  have hs : (∑ w ∈ S, tensorEpsilon q (Fin.cons a w) ^ 2) =
      ∑ w : Fin n → Fin (n+1), tensorEpsilon q (Fin.cons a w) ^ 2 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w _ hw
    have hz : tensorEpsilon q (Fin.cons a w) = 0 := by
      by_contra h
      exact hw (by simpa [S] using tensorEpsilon_cons_ne_zero_imp_avoid q h)
    simp [hz]
  have hmap : (∑ w : Fin n → Fin n, tensorEpsilon q (Fin.cons a (a.succAbove ∘ w)) ^ 2) =
      ∑ w ∈ S, tensorEpsilon q (Fin.cons a w) ^ 2 := by
    apply Finset.sum_bij (fun w _ => a.succAbove ∘ w)
    · intro w _
      simp [S, Function.comp_def, Fin.succAbove_ne]
    · intro w _ v _ h
      funext j
      exact Fin.succAbove_right_injective (congrFun h j)
    · intro w hw
      have hw' : ∀ j, w j ≠ a := by simpa [S] using hw
      choose v hv using fun j => (Fin.exists_succAbove_eq_iff).mpr (hw' j)
      exact ⟨v, Finset.mem_univ _, funext hv⟩
    · intros
      rfl
  rw [← hs, ← hmap, tensorEpsilonSquaredNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tensorEpsilon_cons_avoid, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, neg_sq]

/-- The factor added to the squared norm by one more letter. -/
theorem tensorEpsilonSquaredNorm_succ (q : K) (hq : q ≠ 0) (n : ℕ) :
    tensorEpsilonSquaredNorm q (n + 1) =
      tensorEpsilonSquaredNorm q n * (qInteger q (n + 1) * q ^ n) := by
  rw [tensorEpsilonSquaredNorm_eq_geometric q (n + 1), Finset.prod_range_succ,
    tensorEpsilonSquaredNorm_eq_geometric q n, qInteger_succ_mul_pow q hq]

end QuantumCharacteristicIdentities
