module

public import QuantumCharacteristicIdentities.Reflection
public import QuantumCharacteristicIdentities.StandardTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The standard two-generator-space example

In dimension two all the coefficients of the reflection equation can be
computed in the universal algebra. This gives the characteristic identity
and the two Newton relations in the normalization of the 1995 paper.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RankTwo

open Reflection

variable {K A : Type*} [Field K] [Ring A] [_root_.Algebra K A]

/-- The standard braid matrix in dimension two. -/
abbrev braid (q : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K := standardR q

private theorem mul_scalar (a : A) (z : K) : a * algebraMap K A z = z • a :=
  (Algebra.commutes z a).symm.trans (Algebra.smul_def z a).symm

private theorem inv_mul_delta (q : K) (hq : q ≠ 0) :
    q⁻¹ * (q - q⁻¹) = 1 - (q⁻¹) ^ 2 := by rw [mul_sub, inv_mul_cancel₀ hq, pow_two]

/-- Six entrywise consequences of the two-dimensional reflection equation. -/
structure EntryRelations (q : K) (a b c d : A) : Prop where
  ba : b * a = q ^ 2 • (a * b)
  ac : a * c = q ^ 2 • (c * a)
  ad : a * d = d * a
  bc : b * c - c * b = (1 - (q⁻¹) ^ 2) • (a * d - a * a)
  db : d * b - b * d = (1 - (q⁻¹) ^ 2) • (a * b)
  cd : c * d - d * c = (1 - (q⁻¹) ^ 2) • (c * a)

theorem entryRelations (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) : EntryRelations q (L 0 0) (L 0 1) (L 1 0) (L 1 1) := by
  have h02 := congrFun (congrFun h ((0, 0) : Fin 2 × Fin 2)) ((1, 0) : Fin 2 × Fin 2)
  have h20 := congrFun (congrFun h ((1, 0) : Fin 2 × Fin 2)) ((0, 0) : Fin 2 × Fin 2)
  have h11 := congrFun (congrFun h ((0, 1) : Fin 2 × Fin 2)) ((0, 1) : Fin 2 × Fin 2)
  have h12 := congrFun (congrFun h ((0, 1) : Fin 2 × Fin 2)) ((1, 0) : Fin 2 × Fin 2)
  have h13 := congrFun (congrFun h ((0, 1) : Fin 2 × Fin 2)) ((1, 1) : Fin 2 × Fin 2)
  have h31 := congrFun (congrFun h ((1, 1) : Fin 2 × Fin 2)) ((0, 1) : Fin 2 × Fin 2)
  simp [relationLeft, relationRight, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    firstLeg, scalarMatrix, Matrix.map, standardR_apply] at h02 h20 h11 h12 h13 h31
  simp only [← map_sub, mul_scalar, ← Algebra.smul_def, smul_mul_assoc, smul_smul,
    add_mul, smul_add] at h02 h20 h11 h12 h13 h31
  have hqδ : q * (q - q⁻¹) = q * q - 1 := by rw [mul_sub, mul_inv_cancel₀ hq]
  have hδq : (q - q⁻¹) * q = q * q - 1 := (mul_comm _ _).trans hqδ
  have hδδ : (q - q⁻¹) * (q - q⁻¹) = q * (q - q⁻¹) - (1 - (q⁻¹) ^ 2) := by
    rw [← inv_mul_delta q hq]; ring
  constructor
  · simpa only [pow_two] using h02.symm
  · simpa only [pow_two] using h20
  · linear_combination (norm := module) -h11
  · have hscale := congrArg ((q⁻¹) • · : A → A) h12
    simp only [smul_add, smul_smul, inv_mul_delta q hq, inv_mul_cancel₀ hq, one_smul] at hscale
    simp only [smul_sub]
    linear_combination (norm := module) -hscale
  · simp only [hδδ, hqδ] at h13
    linear_combination (norm := module) h13
  · simp only [hδδ, hqδ, hδq] at h31
    linear_combination (norm := module) -h31

/-- The normalized degree-one coefficient in the characteristic identity. -/
def sigma₁ (q : K) (L : Matrix (Fin 2) (Fin 2) A) : A :=
  (q⁻¹) ^ 2 • L 0 0 + L 1 1

/-- The degree-two coefficient in entrywise form. -/
def sigma₂ (q : K) (L : Matrix (Fin 2) (Fin 2) A) : A :=
  (q⁻¹) ^ 2 • (L 1 1 * L 0 0) - L 1 0 * L 0 1

/-- The scalar diagonal matrix with an algebra-valued coefficient. -/
def diagonal (x : A) : Matrix (Fin 2) (Fin 2) A := fun i j => if i = j then x else 0

private theorem inv_sq_mul_q_sq (q : K) (hq : q ≠ 0) : (q⁻¹) ^ 2 * q ^ 2 = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]

/-- The two-dimensional characteristic identity (2.17) in the reflection algebra. -/
theorem cayleyHamilton (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) : L ^ 2 - L * diagonal (sigma₁ q L) + diagonal (sigma₂ q L) = 0 := by
  obtain ⟨hba, hac, had, hbc, hdb, hcd⟩ := entryRelations q hq L h
  have hbaa := congrArg ((q⁻¹) ^ 2 • · : A → A) hba
  have haca := congrArg ((q⁻¹) ^ 2 • · : A → A) hac
  simp only [smul_smul, inv_sq_mul_q_sq q hq, one_smul] at hbaa haca
  simp only [smul_sub] at hbc
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.sum_univ_two, diagonal, sigma₁, sigma₂, mul_add]
  · rw [← had]
    linear_combination (norm := module) hbc
  · linear_combination (norm := module) -hbaa
  · linear_combination (norm := module) -hcd

/-- Contract on both sides with the Levi-Civita vector `(0,1,-q,0)`. -/
def epsilonContraction (q : K) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) A) : A :=
  M (0, 1) (0, 1) - q • M (0, 1) (1, 0) - q • M (1, 0) (0, 1) +
    q ^ 2 • M (1, 0) (1, 0)

theorem epsilonContraction_firstLeg (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A) :
    (q⁻¹) ^ 2 • epsilonContraction q (firstLeg L) = sigma₁ q L := by
  simp [epsilonContraction, firstLeg, sigma₁, smul_add, smul_smul, pow_ne_zero 2 hq]

theorem epsilonContraction_square (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) :
    epsilonContraction q ((firstLeg L * scalarMatrix (braid q)) ^ 2) = (1 + q ^ 2) • sigma₂ q L := by
  obtain ⟨_, _, had, hbc, _, _⟩ := entryRelations q hq L h
  have hqδ : q * (q - q⁻¹) = q * q - 1 := by rw [mul_sub, mul_inv_cancel₀ hq]
  have hδq : (q - q⁻¹) * q = q * q - 1 := (mul_comm _ _).trans hqδ
  have hδsq : (q - q⁻¹) * (q - q⁻¹) = q ^ 2 - 2 + (q⁻¹) ^ 2 := by
    rw [sub_mul, hqδ, inv_mul_delta q hq]; ring
  simp [epsilonContraction, pow_two, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    firstLeg, scalarMatrix, Matrix.map, standardR_apply]
  simp only [← map_sub, mul_scalar, smul_mul_assoc, mul_smul_comm, smul_smul, hqδ, hδq, hδsq]
  simp only [sigma₂, smul_sub, smul_smul]
  rw [← had]
  simp only [smul_sub] at hbc
  linear_combination (norm := skip) -hbc
  match_scalars <;> field_simp <;> ring

/-- Formula (2.7) in rank two, including the nonzero top tensor norm hypothesis. -/
theorem sigma₂_eq_normalized_contraction (q : K) (hq : q ≠ 0) (hnorm : 1 + q ^ 2 ≠ 0)
    (L : Matrix (Fin 2) (Fin 2) A) (h : Satisfies (braid q) L) :
    sigma₂ q L = (1 + q ^ 2)⁻¹ • epsilonContraction q ((firstLeg L * scalarMatrix (braid q)) ^ 2) := by
  rw [epsilonContraction_square q hq L h, smul_smul, inv_mul_cancel₀ hnorm, one_smul]

/-- The second Newton relation (2.11) in rank two. The first is the definition of `sigma₁`. -/
theorem newton_two (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) :
    (1 + (q⁻¹) ^ 2) • sigma₂ q L - sigma₁ q L * sigma₁ q L + sigma₁ q (L ^ 2) = 0 := by
  let s := sigma₁ q L
  let e := sigma₂ q L
  have hCH := cayleyHamilton q hq L h
  have h₀ : (L ^ 2) 0 0 - L 0 0 * s + e = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, diagonal, s, e] using
      (congrFun (congrFun hCH (0 : Fin 2)) (0 : Fin 2))
  have h₁ : (L ^ 2) 1 1 - L 1 1 * s + e = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, diagonal, s, e] using
      (congrFun (congrFun hCH (1 : Fin 2)) (1 : Fin 2))
  have hs : s * s = (q⁻¹) ^ 2 • (L 0 0 * s) + L 1 1 * s := by
    change ((q⁻¹) ^ 2 • L 0 0 + L 1 1) * s = _
    rw [add_mul, smul_mul_assoc]
  have scaled := congrArg (((q⁻¹) ^ 2) • · : A → A) h₀
  simp only [smul_add, smul_sub, smul_zero] at scaled
  change (1 + (q⁻¹) ^ 2) • e - s * s + ((q⁻¹) ^ 2 • (L ^ 2) 0 0 + (L ^ 2) 1 1) = 0
  rw [hs]
  linear_combination (norm := module) scaled + h₁

/-- The characteristic identity for the universal generating matrix. -/
theorem universal_cayleyHamilton (q : K) (hq : q ≠ 0) :
    let L := generators (braid q)
    L ^ 2 - L * diagonal (sigma₁ q L) + diagonal (sigma₂ q L) = 0 :=
  cayleyHamilton q hq _ (generators_satisfy _)

/-- The two papers give the same first coefficient in the standard rank-two example. -/
theorem sigma₁_eq_standardTraces (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A) :
    sigma₁ q L = q⁻¹ • standardTrace1995 q L ∧ sigma₁ q L = q • standardTrace1997 q L := by
  have d₀ : standardDEntry q (0 : Fin 2) = q⁻¹ := by
    change q ^ (-1 : ℤ) = q⁻¹
    exact zpow_neg_one q
  have d₁ : standardDEntry q (1 : Fin 2) = q := by
    change q ^ (1 : ℤ) = q
    exact zpow_one q
  have h95 : sigma₁ q L = q⁻¹ • standardTrace1995 q L := by
    rw [standardTrace1995, Trace.weighted_diagonal, Fin.sum_univ_two, d₀, d₁]
    simp only [sigma₁, ← Algebra.smul_def, smul_add, smul_smul, pow_two,
      inv_mul_cancel₀ hq, one_smul]
  refine ⟨h95, ?_⟩
  rw [standardTrace1997_eq q hq, ← Algebra.smul_def, smul_smul, h95]
  congr 1
  field_simp

end QuantumCharacteristicIdentities.RankTwo
