module

public import QuantumCharacteristicIdentities.EpsilonContraction
public import QuantumCharacteristicIdentities.StandardClosed
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp

/-!
# Shifted overlap of the top alternating tensors

Contracting the two standard top tensors on their `n` common legs, with
the first leg of one tensor and the last leg of the other left open,
gives a scalar multiple of the identity. This contraction is used in
the matrix evaluation of the characteristic polynomial.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped BigOperators

variable {K : Type*} [Field K] {n : ℕ}

private theorem ofFn_fin_snoc {ι : Type*} (word : Fin n → ι) (a : ι) :
    List.ofFn (Fin.snoc word a) = List.ofFn word ++ [a] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem inversionNumber_append_singleton {ι : Type*} [LinearOrder ι]
    (word : List ι) (a : ι) :
    inversionNumber (word ++ [a]) = inversionNumber word + word.countP (fun b => decide (a < b)) := by
  induction word with
  | nil => simp [inversionNumber]
  | cons b word ih =>
    simp only [List.cons_append, inversionNumber, List.countP_append, List.countP_cons,
      List.countP_nil, ih]
    omega

private theorem countP_ofFn_gt_of_nodup (f : Fin (n + 1) → Fin (n + 1))
    (hn : (List.ofFn f).Nodup) (a : Fin (n + 1)) :
    (List.ofFn f).countP (fun b => decide (a < b)) = n - a.val := by
  have hp := perm_finRange_of_nodup hn List.length_ofFn
  rw [hp.countP_eq]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter fun b => decide (a < b)), List.toFinset_filter]
  convert Fin.card_Ioi a using 2
  · ext b
    simp [Finset.mem_Ioi]
  · omega

/-- Appending a color to a word avoiding it contributes one inversion for
 each larger color. -/
theorem tensorEpsilon_snoc_avoid (q : K) (a : Fin (n + 1)) (w : Fin n → Fin n) :
    tensorEpsilon q (Fin.snoc (a.succAbove ∘ w) a) = (-q) ^ (n - a.val) * tensorEpsilon q w := by
  have hword : List.ofFn (Fin.snoc (a.succAbove ∘ w) a) = (List.ofFn w).map a.succAbove ++ [a] := by
    rw [ofFn_fin_snoc]
    exact congrArg (· ++ [a]) (List.ofFn_comp' w a.succAbove)
  have hn : ((List.ofFn w).map a.succAbove ++ [a]).Nodup ↔ (List.ofFn w).Nodup := by
    rw [List.nodup_append_comm, List.singleton_append, List.nodup_cons,
      List.nodup_map_iff Fin.succAbove_right_injective]
    simp
  unfold tensorEpsilon
  rw [hword]
  by_cases hw : (List.ofFn w).Nodup
  · have hfull : (List.ofFn (Fin.snoc (a.succAbove ∘ w) a)).Nodup := hword ▸ hn.mpr hw
    have hcount := countP_ofFn_gt_of_nodup _ hfull a
    simp only [hword, List.countP_append, List.countP_cons, lt_irrefl, decide_false,
      List.countP_nil, Bool.false_eq_true, ite_false, add_zero] at hcount
    simp only [quantumEpsilon, hw, hn.mpr hw, ite_true, inversionNumber_append_singleton, hcount,
      inversionNumber_map_strictMono (Fin.strictMono_succAbove a), pow_add, mul_comm]
  · simp only [quantumEpsilon, hw, mt hn.mp hw, ite_false, mul_zero]

private theorem tensorEpsilon_snoc_eq_scaled_cons (q : K) (hq : q ≠ 0)
    (w : Fin n → Fin (n + 1)) (a : Fin (n + 1)) :
    tensorEpsilon q (Fin.snoc w a) = ((-q) ^ (n - a.val) / (-q) ^ a.val) *
      tensorEpsilon q (Fin.cons a w) := by
  by_cases ha : ∀ j, w j ≠ a
  · choose v hv using fun j => Fin.exists_succAbove_eq_iff.mpr (ha j)
    have hw : a.succAbove ∘ v = w := funext hv
    rw [← hw, tensorEpsilon_snoc_avoid, tensorEpsilon_cons_avoid, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr hq))]
  · push Not at ha
    obtain ⟨j, hj⟩ := ha
    have hm : a ∈ List.ofFn w := List.mem_ofFn.mpr ⟨j, hj⟩
    have hcons : ¬(List.ofFn (Fin.cons a w)).Nodup := by
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.nodup_cons, hm,
        not_true_eq_false, false_and, not_false_eq_true]
    have hsnoc : ¬(List.ofFn (Fin.snoc w a)).Nodup := by
      rw [ofFn_fin_snoc, List.nodup_append_comm, List.singleton_append, List.nodup_cons]
      simp [hm]
    simp only [tensorEpsilon, quantumEpsilon, hcons, hsnoc, ite_false, mul_zero]

/-- Contract the common tensor positions of a standard top tensor and
its normalized covector with the free positions at opposite ends. -/
noncomputable def standardShiftedEpsilonOverlap (q : K) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun a b => ∑ w : Fin n → Fin (n + 1),
    tensorEpsilonCovector q (n + 1) (Fin.snoc w a) * tensorEpsilon q (Fin.cons b w)

/-- Shifted overlap is the scalar `(-1)^n/[n+1]_q` times the identity. -/
theorem standardShiftedEpsilonOverlap_eq_smul_one (q : K) (hq : q ≠ 0) (n : ℕ)
    (hquantum : ∀ i ≤ n, qInteger q (i + 1) ≠ 0) :
    standardShiftedEpsilonOverlap q n = ((-1 : K) ^ n / qInteger q (n + 1)) • 1 := by
  ext a b
  change (∑ w : Fin n → Fin (n + 1),
    tensorEpsilonCovector q (n + 1) (Fin.snoc w a) * tensorEpsilon q (Fin.cons b w)) = _
  simp only [tensorEpsilonCovector, Pi.smul_apply, smul_eq_mul]
  simp_rw [tensorEpsilon_snoc_eq_scaled_cons q hq, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases hab : a = b
  · subst b
    simp only [← pow_two, tensorEpsilon_cons_sq_sum, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    have hp : ((q ^ 2) ^ a.val) = (-q) ^ a.val * (-q) ^ a.val := by
      rw [← mul_pow, neg_mul_neg, pow_two]
    have hn := tensorEpsilonSquaredNorm_ne_zero q hq n (fun i hi => hquantum i (by omega))
    have ha : a.val ≤ n := by omega
    have hscalar : (-q) ^ (n - a.val) * (-q) ^ a.val = (-q) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel ha]
    rw [hp, tensorEpsilonSquaredNorm_succ q hq]
    field_simp [hq, hn, hquantum n le_rfl, pow_ne_zero _ (neg_ne_zero.mpr hq)]
    rw [hscalar, ← neg_one_mul q, mul_pow, mul_comm]
  · have hoff (w : Fin n → Fin (n + 1)) :
        tensorEpsilon q (Fin.cons a w) * tensorEpsilon q (Fin.cons b w) = 0 :=
      tensorEpsilon_cons_mul_eq_zero_of_ne q hab w
    simp [hoff, Matrix.one_apply_ne hab]

/-- The shifted contraction can be cancelled in the characteristic evaluation. -/
theorem standardShiftedEpsilonOverlap_isUnit (q : K) (hq : q ≠ 0) (n : ℕ)
    (hquantum : ∀ i ≤ n, qInteger q (i + 1) ≠ 0) : IsUnit (standardShiftedEpsilonOverlap q n) := by
  rw [standardShiftedEpsilonOverlap_eq_smul_one q hq n hquantum]
  have hu : IsUnit ((-1 : K) ^ n / qInteger q (n + 1)) :=
    isUnit_iff_ne_zero.mpr (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (hquantum n le_rfl))
  simpa only [Algebra.algebraMap_eq_smul_one] using
    hu.map (algebraMap K (Matrix (Fin (n + 1)) (Fin (n + 1)) K))

private theorem tensorEpsilon_snoc_sq_sum (q : K) (hq : q ≠ 0) (a : Fin (n + 1)) :
    (∑ w : Fin n → Fin (n + 1), tensorEpsilon q (Fin.snoc w a) ^ 2) =
      (q ^ 2) ^ (n - a.val) * tensorEpsilonSquaredNorm q n := by
  simp_rw [tensorEpsilon_snoc_eq_scaled_cons q hq, mul_pow]
  rw [← Finset.mul_sum, tensorEpsilon_cons_sq_sum, ← mul_assoc]
  congr 1
  have hpow (m : ℕ) : ((-q) ^ m) ^ 2 = (q ^ 2) ^ m := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_sq]
  rw [div_pow, hpow, hpow, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hq))]

/-- The normalized top tensor's partial contraction with the last leg left open. -/
noncomputable def standardLastEpsilonWeight (q : K) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun a b => ∑ w : Fin n → Fin (n + 1),
    tensorEpsilonCovector q (n + 1) (Fin.snoc w a) * tensorEpsilon q (Fin.snoc w b)

/-- The last open leg has the reverse diagonal weights of the first open leg. -/
theorem standardLastEpsilonWeight_eq (q : K) (hq : q ≠ 0) (n : ℕ)
    (hquantum : ∀ i ≤ n, qInteger q (i + 1) ≠ 0) :
    standardLastEpsilonWeight q n =
      (qInteger q (n + 1))⁻¹ • Matrix.diagonal (fun i => standardDEntry q i.rev) := by
  ext a b
  change (∑ w : Fin n → Fin (n + 1),
    tensorEpsilonCovector q (n + 1) (Fin.snoc w a) * tensorEpsilon q (Fin.snoc w b)) = _
  simp only [tensorEpsilonCovector, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  by_cases hab : a = b
  · subst b
    rw [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    simp_rw [← pow_two, tensorEpsilon_snoc_sq_sum q hq]
    have ha : a.val ≤ n := by omega
    have hpow : (q ^ 2) ^ (n - a.val) = standardDEntry q a.rev * q ^ n := by
      rw [standardDEntry, ← zpow_natCast q n, ← zpow_add₀ hq, ← pow_mul, ← zpow_natCast]
      congr 1
      simp only [Fin.val_rev, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub ha,
        Nat.cast_add, Nat.cast_one]
      omega
    have hn := tensorEpsilonSquaredNorm_ne_zero q hq n (fun i hi => hquantum i (by omega))
    rw [hpow, tensorEpsilonSquaredNorm_succ q hq]
    field_simp [hq, hn, hquantum n le_rfl]
  · have hoff (w : Fin n → Fin (n + 1)) :
      tensorEpsilon q (Fin.snoc w a) * tensorEpsilon q (Fin.snoc w b) = 0 := by
        rw [tensorEpsilon_snoc_eq_scaled_cons q hq, tensorEpsilon_snoc_eq_scaled_cons q hq,
          mul_mul_mul_comm, tensorEpsilon_cons_mul_eq_zero_of_ne q hab, mul_zero]
    simp [hoff, Matrix.diagonal_apply_ne _ hab]

end QuantumCharacteristicIdentities
