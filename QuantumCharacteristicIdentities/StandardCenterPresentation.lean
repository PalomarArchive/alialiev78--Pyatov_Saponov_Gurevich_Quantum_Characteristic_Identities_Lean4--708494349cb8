module

public import QuantumCharacteristicIdentities.RankTwo
public import QuantumCharacteristicIdentities.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Rank-two reflection equation in Weyl algebra coordinates

The six entrywise relations of the standard two-dimensional reflection
algebra admit the coordinates `a, b, c, t, δ` with central `t, δ`. The
two products `c b` and `b c` are related by dilating `a` by `q²`.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RankTwo

open Reflection

variable {K A : Type*} [Field K] [Ring A] [_root_.Algebra K A]

private theorem mul_scalar' (a : A) (z : K) : a * algebraMap K A z = z • a :=
  (Algebra.commutes z a).symm.trans (Algebra.smul_def z a).symm

private theorem inv_sq_mul_q_sq' (q : K) (hq : q ≠ 0) : (q⁻¹) ^ 2 * q ^ 2 = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]

set_option maxHeartbeats 600000 in
/-- The six entry relations are sufficient for the matrix reflection equation. -/
theorem satisfies_of_entryRelations (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : EntryRelations q (L 0 0) (L 0 1) (L 1 0) (L 1 1)) : Satisfies (braid q) L := by
  obtain ⟨hba, hac, had, hbc, hdb, hcd⟩ := h
  have hqδ : q * (q - q⁻¹) = q * q - 1 := by rw [mul_sub, mul_inv_cancel₀ hq]
  have hδq : (q - q⁻¹) * q = q * q - 1 := (mul_comm _ _).trans hqδ
  have hδδ : (q - q⁻¹) * (q - q⁻¹) = q * q - 2 + (q⁻¹) ^ 2 := by
    calc
      _ = (q - q⁻¹) * q - (q * q⁻¹ - q⁻¹ * q⁻¹) := by ring
      _ = _ := by rw [hδq, mul_inv_cancel₀ hq, pow_two]; ring
  have hqη : q * (1 - (q⁻¹) ^ 2) = q - q⁻¹ := by
    rw [mul_sub, mul_one, pow_two, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  have hinvQ : q⁻¹ * q ^ 2 = q := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have hba' := congrArg ((q⁻¹) • · : A → A) hba
  have hac' := congrArg ((q⁻¹) • · : A → A) hac
  have hbc' := congrArg (q • · : A → A) hbc
  have hdb' := congrArg (q • · : A → A) hdb
  have hcd' := congrArg (q • · : A → A) hcd
  simp only [smul_smul, hinvQ] at hba' hac'
  simp only [smul_smul, smul_sub, hqη] at hbc' hdb' hcd'
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [relationLeft, relationRight, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      firstLeg, scalarMatrix, Matrix.map, standardR_apply] <;>
    try simp only [← map_sub, mul_scalar', ← Algebra.smul_def, smul_mul_assoc, smul_smul,
      add_mul, smul_add, hqδ, hδq, hδδ] <;>
    try module
  · linear_combination (norm := module) hba'
  · simpa only [pow_two] using hba.symm
  · linear_combination (norm := module) -hac'
  · rw [had]; abel
  · linear_combination (norm := module) -hbc'
  · linear_combination (norm := module) hdb
  · simpa only [pow_two] using hac
  · rw [← had]
    linear_combination (norm := module) hbc'
  · exact had
  · linear_combination (norm := module) -hdb'
  · linear_combination (norm := module) -hcd
  · linear_combination (norm := module) hcd' 

/-- The degree-one characteristic coefficient commutes with each matrix entry. -/
theorem sigma₁_commutes_entry (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) (i j : Fin 2) : Commute (sigma₁ q L) (L i j) := by
  obtain ⟨hba, hac, had, _, hdb, hcd⟩ := entryRelations q hq L h
  have hb' := congrArg ((q⁻¹) ^ 2 • · : A → A) hba
  have hc' := congrArg ((q⁻¹) ^ 2 • · : A → A) hac
  simp only [smul_smul, inv_sq_mul_q_sq' q hq, one_smul] at hb' hc'
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> change _ * _ = _ * _ <;>
    simp only [sigma₁, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  · rw [had]
  · linear_combination (norm := module) hdb - hb'
  · linear_combination (norm := module) hc' - hcd
  · rw [had]

private theorem diagonal_eq_scalar (r : A) : diagonal r = Matrix.scalar (Fin 2) r := by
  ext i j
  by_cases h : i = j <;> simp [diagonal, h]

/-- The second characteristic coefficient commutes with every entry as a
consequence of the degree-two characteristic identity. -/
theorem sigma₂_commutes_entry (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) (i j : Fin 2) : Commute (sigma₂ q L) (L i j) := by
  have ht : Commute (Matrix.scalar (Fin 2) (sigma₁ q L)) L :=
    Matrix.scalar_commute_iff.mpr (Matrix.ext fun a b => sigma₁_commutes_entry q hq L h a b)
  have hc := eq_neg_of_add_eq_zero_right (cayleyHamilton q hq L h)
  rw [diagonal_eq_scalar, diagonal_eq_scalar, neg_sub] at hc
  have hd : Commute (Matrix.scalar (Fin 2) (sigma₂ q L)) L := by
    rw [hc]
    exact ((Commute.refl L).mul_left ht).sub_left ((Commute.refl L).pow_left 2)
  exact congrFun (congrFun (Matrix.scalar_commute_iff.mp hd) i) j

/-- First characteristic generator in the center of the universal rank-two algebra. -/
theorem universal_sigma₁_central (q : K) (hq : q ≠ 0) :
    sigma₁ q (generators (braid q)) ∈ Subalgebra.center K (Reflection.Algebra (braid q)) := by
  apply Subalgebra.mem_center_iff.mpr
  intro w
  exact (Trace.commute_all_of_commute_generators _ (fun i j =>
    (sigma₁_commutes_entry q hq _ (generators_satisfy _) i j).eq) w).symm

/-- Second characteristic generator in the center of the universal rank-two algebra. -/
theorem universal_sigma₂_central (q : K) (hq : q ≠ 0) :
    sigma₂ q (generators (braid q)) ∈ Subalgebra.center K (Reflection.Algebra (braid q)) := by
  apply Subalgebra.mem_center_iff.mpr
  intro w
  exact (Trace.commute_all_of_commute_generators _ (fun i j =>
    (sigma₂_commutes_entry q hq _ (generators_satisfy _) i j).eq) w).symm

/-- The deformed commutators in generalized Weyl algebra form. -/
structure WeylRelations (q : K) (a b c t δ : A) : Prop where
  ba : b * a = q ^ 2 • (a * b)
  ac : a * c = q ^ 2 • (c * a)
  ta : Commute t a
  tb : Commute t b
  tc : Commute t c
  da : Commute δ a
  db : Commute δ b
  dc : Commute δ c
  dt : Commute δ t
  cb : c * b = (q⁻¹) ^ 2 • (a * (t - (q⁻¹) ^ 2 • a)) - δ
  bc : b * c = a * (t - a) - δ

/-- Rewrite the reflection equation in generalized Weyl algebra coordinates. -/
theorem weylRelations (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (h : Satisfies (braid q) L) :
    WeylRelations q (L 0 0) (L 0 1) (L 1 0) (sigma₁ q L) (sigma₂ q L) := by
  obtain ⟨hba, hac, had, hbc, _, _⟩ := entryRelations q hq L h
  let ht := sigma₁_commutes_entry q hq L h
  let hδ := sigma₂_commutes_entry q hq L h
  refine ⟨hba, hac, ht 0 0, ht 0 1, ht 1 0, hδ 0 0, hδ 0 1, hδ 1 0, ?_, ?_, ?_⟩
  · exact ((hδ 0 0).smul_right _).add_right (hδ 1 1)
  · simp only [sigma₁, add_sub_cancel_left, sigma₂, had, sub_sub_cancel]
  · simp only [sigma₁, sigma₂, mul_sub, mul_add, mul_smul_comm, had, sub_sub_eq_add_sub,
      smul_sub] at hbc ⊢
    linear_combination (norm := module) hbc

/-- Recover the fourth matrix entry from the central trace. -/
def weylMatrix (q : K) (a b c t : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a, b; c, t - (q⁻¹) ^ 2 • a]

/-- A representation of the Weyl relations gives a representation of the
standard reflection equation. -/
theorem weylMatrix_satisfies (q : K) (hq : q ≠ 0) {a b c t δ : A}
    (h : WeylRelations q a b c t δ) : Satisfies (braid q) (weylMatrix q a b c t) := by
  apply satisfies_of_entryRelations q hq
  change EntryRelations q a b c (t - (q⁻¹) ^ 2 • a)
  have hb' := congrArg ((q⁻¹) ^ 2 • · : A → A) h.ba
  have hc' := congrArg ((q⁻¹) ^ 2 • · : A → A) h.ac
  simp only [smul_smul, inv_sq_mul_q_sq' q hq, one_smul] at hb' hc'
  have hcb := h.cb
  have hbc := h.bc
  refine ⟨h.ba, h.ac, ?_, ?_, ?_, ?_⟩
  · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h.ta.eq]
  · simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul] at hcb hbc ⊢
    linear_combination (norm := module) hbc - hcb
  · rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h.tb.eq]
    linear_combination (norm := module) hb'
  · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h.tc.eq]
    linear_combination (norm := module) hc'

@[simp] theorem sigma₁_weylMatrix (q : K) (a b c t : A) :
    sigma₁ q (weylMatrix q a b c t) = t := by
  change (q⁻¹) ^ 2 • a + (t - (q⁻¹) ^ 2 • a) = t
  abel

@[simp] theorem sigma₂_weylMatrix (q : K) {a b c t δ : A}
    (h : WeylRelations q a b c t δ) : sigma₂ q (weylMatrix q a b c t) = δ := by
  change (q⁻¹) ^ 2 • ((t - (q⁻¹) ^ 2 • a) * a) - c * b = δ
  rw [h.cb, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h.ta.eq]
  abel

end QuantumCharacteristicIdentities.RankTwo
