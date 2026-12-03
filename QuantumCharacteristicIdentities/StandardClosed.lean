module

public import QuantumCharacteristicIdentities.StandardR
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K ι : Type*} [Field K] [LinearOrder ι]

/-- The first partial transpose of the unbraided standard matrix `P R`. -/
def standardRPartialTranspose (q : K) : Matrix (ι × ι) (ι × ι) K :=
  fun a b => standardR q (a.2, b.1) (a.1, b.2)

theorem standardRPartialTranspose_apply (q : K) (a b : ι × ι) :
    standardRPartialTranspose q a b =
      (if a = b then (if a.1 = a.2 then q else 1) else 0) +
      (if a.1 = a.2 ∧ b.1 = b.2 ∧ a.1 < b.1 then q - q⁻¹ else 0) := by
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  simp only [standardRPartialTranspose, standardR_apply, Prod.mk.injEq]
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · have h' : ¬ (j = l ∧ k = i) := by
      exact fun ⟨hjl, hki⟩ => h ⟨hki.symm, hjl⟩
    simp only [h, h', ite_false, zero_add]
    by_cases hij : i = j
    · subst j
      by_cases hkl : k = l
      · simp [hkl]
      · simp [hkl]
    · simp [hij, Ne.symm hij]

/-- Thus the standard `GL_q(N)` symmetry is closed for each nonzero `q`. -/
theorem standardR_closed [Fintype ι] (q : K) (hq : q ≠ 0) :
    IsUnit (standardRPartialTranspose q : Matrix (ι × ι) (ι × ι) K) := by
  let e : (ι × ι) ≃ (ι ×ₗ ι) := toLex
  let _ : Fintype (ι ×ₗ ι) := Fintype.ofEquiv (ι × ι) e
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self e]
  have htri : (Matrix.reindex e e (standardRPartialTranspose q)).IsUpperTriangular := by
    intro a b h
    have hne : ofLex a ≠ ofLex b := fun h' => (ne_of_gt h) (e.symm.injective h')
    have hlt : ¬ (ofLex a).1 < (ofLex b).1 := not_lt_of_ge (Prod.Lex.lt_iff'.mp h).1
    change standardRPartialTranspose q (ofLex a) (ofLex b) = 0
    rw [standardRPartialTranspose_apply]
    simp [hne, hlt]
  rw [Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  change standardRPartialTranspose q (ofLex a) (ofLex a) ≠ 0
  rw [standardRPartialTranspose_apply]
  by_cases h : (ofLex a).1 = (ofLex a).2 <;> simp [h, hq]

theorem standardRPartialTranspose_mulVec_diagonal [Fintype ι] (q : K) (w : ι → K)
    (a b : ι) :
    (standardRPartialTranspose q *ᵥ (fun p : ι × ι => if p.1 = p.2 then w p.1 else 0)) (a, b) =
      if a = b then q * w a + (q - q⁻¹) * ∑ c, (if a < c then w c else 0) else 0 := by
  simp only [Matrix.mulVec, dotProduct, standardRPartialTranspose_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    congr 1
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : a < c
    · simp only [h, true_and, and_true, ite_true]
      exact Finset.sum_ite_eq _ _ _ |>.trans (by simp)
    · simp [h]
  · simp [hab]

/-- Identifying the inverse contraction reduces to a scalar identity for the diagonal weights. -/
theorem standardR_weight_of_inverse_eq [Fintype ι] (q : K) (d : ι → K)
    (inv : Matrix (ι × ι) (ι × ι) K) (h : inv * standardRPartialTranspose q = 1)
    (hd : ∀ a, q * d a + (q - q⁻¹) * ∑ c, (if a < c then d c else 0) = 1) :
    (fun a b => ∑ c, inv (b, a) (c, c)) = (Matrix.diagonal d : Matrix ι ι K) := by
  let v : ι × ι → K := fun p => if p.1 = p.2 then d p.1 else 0
  let u : ι × ι → K := fun p => if p.1 = p.2 then 1 else 0
  have hu : standardRPartialTranspose q *ᵥ v = u := by
    funext ⟨a, b⟩
    simpa [v, u, hd] using standardRPartialTranspose_mulVec_diagonal q d a b
  have hv : inv *ᵥ u = v := by
    rw [← hu, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  ext a b
  have hentry := congrFun hv (b, a)
  simp only [Matrix.mulVec, dotProduct, u, v, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type] at hentry
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hentry
  by_cases hab : a = b
  · subst b
    simpa using hentry
  · simpa [Matrix.diagonal_apply, hab, Ne.symm hab] using hentry

/-- The diagonal entries of the matrix `D` in Pyatov–Saponov (1995), (2.4). -/
def standardDEntry (q : K) {N : ℕ} (i : Fin N) : K :=
  q ^ (2 * (i.val : ℤ) - (N : ℤ) + 1)

/-- The normalized diagonal entries of the inverse-contraction trace in (2.9) of 1997. -/
def standardCEntry (q : K) {N : ℕ} (i : Fin N) : K :=
  q ^ (2 * (i.val : ℤ) - 2 * (N : ℤ) + 1)

theorem standardCEntry_eq_mul_DEntry (q : K) (hq : q ≠ 0) {N : ℕ} (i : Fin N) :
    standardCEntry q i = (q ^ N)⁻¹ * standardDEntry q i := by
  rw [standardCEntry, standardDEntry, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq]
  congr 1
  omega

private theorem sum_tail_sub (f : ℕ → K) (m i : ℕ) (h : i < m) :
    (∑ j : Fin m, if i < j.val then f (j.val + 1) - f j.val else 0) = f m - f (i + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases him : i < m
    · rw [ite_eq_left him, ih him]
      abel
    · have e : i = m := by omega
      subst i
      simp only [Nat.lt_irrefl, ite_false, add_zero, sub_self]
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_lt_of_ge j.isLt.le)

/-- The scalar recurrence characterizing the trace normalization of the closed standard braiding. -/
theorem standardCEntry_balance (q : K) (hq : q ≠ 0) {N : ℕ} (i : Fin N) :
    q * standardCEntry q i + (q - q⁻¹) * ∑ j : Fin N, (if i < j then standardCEntry q j else 0) = 1 := by
  let f : ℕ → K := fun j => q ^ (2 * (j : ℤ) - 2 * (N : ℤ))
  have hnext (j : Fin N) : q * standardCEntry q j = f (j.val + 1) := by
    have he : (1 : ℤ) + (2 * (j.val : ℤ) - 2 * (N : ℤ) + 1) =
        2 * ((j.val + 1 : ℕ) : ℤ) - 2 * (N : ℤ) := by omega
    simpa only [standardCEntry, zpow_one, he, f] using
      (zpow_add₀ hq 1 (2 * (j.val : ℤ) - 2 * (N : ℤ) + 1)).symm
  have hhere (j : Fin N) : q⁻¹ * standardCEntry q j = f j.val := by
    have he : (-1 : ℤ) + (2 * (j.val : ℤ) - 2 * (N : ℤ) + 1) =
        2 * (j.val : ℤ) - 2 * (N : ℤ) := by omega
    simpa only [standardCEntry, zpow_neg_one, he, f] using
      (zpow_add₀ hq (-1) (2 * (j.val : ℤ) - 2 * (N : ℤ) + 1)).symm
  rw [hnext, Finset.mul_sum]
  have hsum (j : Fin N) :
      (q - q⁻¹) * (if i < j then standardCEntry q j else 0) =
        if i.val < j.val then f (j.val + 1) - f j.val else 0 := by
    by_cases hij : i < j
    · simp only [ite_eq_left hij, ite_eq_left (Fin.lt_def.mp hij), sub_mul, hnext, hhere]
    · simp only [ite_eq_right hij, ite_eq_right (fun h => hij (Fin.lt_def.mpr h)), mul_zero]
  simp_rw [hsum, sum_tail_sub f N i.val i.isLt, add_sub_cancel]
  simp [f]

/-- The standard braid matrix realizes the same normalization in the 1995 and 1997 traces,
with the scalar factor `q⁻ᴺ` between them. -/
theorem standardR_weight_of_inverse (q : K) (hq : q ≠ 0) {N : ℕ}
    (inv : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (h : inv * standardRPartialTranspose q = 1) :
    (fun a b => ∑ c, inv (b, a) (c, c)) = (q ^ N)⁻¹ • Matrix.diagonal (standardDEntry q) := by
  rw [standardR_weight_of_inverse_eq q (standardCEntry q) inv h (standardCEntry_balance q hq)]
  ext a b
  simp [Matrix.diagonal_apply, standardCEntry_eq_mul_DEntry q hq, smul_eq_mul, mul_ite]

end QuantumCharacteristicIdentities
