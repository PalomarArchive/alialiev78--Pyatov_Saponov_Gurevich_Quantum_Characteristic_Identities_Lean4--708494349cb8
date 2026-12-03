module

public import QuantumCharacteristicIdentities.StandardR
public import QuantumCharacteristicIdentities.Reflection
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The first-order reflection relation at a regular diagonal

The standard braid has a Laurent-polynomial form. Evaluation at `1 + ε`
in the dual numbers extracts the linear term of the reflection relation.
At a diagonal matrix with distinct nonzero entries, its coefficient
matrix has rank equal to the number of off-diagonal coordinates.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

omit [Fintype I] in
private theorem standardROneApply (a b : I × I) :
    standardR (1 : K) a b = if a = b.swap then 1 else 0 := by
  simp [standardR_apply, Prod.swap]

/-- Linear coefficient of the standard braid at the parameter one. -/
def standardBraidLinearWeight (a : I × I) : K :=
  if a.1 = a.2 then 1 else if a.1 < a.2 then 2 else 0

/-- First-order correction to the braided reflection relation at q = 1. -/
def standardReflectionLinearTerm (L : Matrix I I K) :
    Matrix (I × I) (I × I) K :=
  let D := diagonal standardBraidLinearWeight
  let P := standardR (1 : K)
  let X := Reflection.firstLeg L
  D * X * P * X + P * X * D * X - (X * D * X * P + X * P * X * D)

/-- The first-order coefficients indexed by pairs of matrix entries. -/
def standardReflectionLinearMatrix (L : Matrix I I K) : Matrix (I × I) (I × I) K :=
  of fun a b => standardReflectionLinearTerm L (a.1, b.1) (a.2, b.2)

omit [Fintype I] in
private theorem firstLeg_diagonal (d : I → K) :
    Reflection.firstLeg (diagonal d) = diagonal (d ∘ Prod.fst) := by
  ext a b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  by_cases h : a' = b' <;> simp [Reflection.firstLeg, diagonal, h, Prod.ext_iff]

theorem standardReflectionLinearTerm_diagonal_apply (d : I → K) (a b : I × I) :
    standardReflectionLinearTerm (diagonal d) a b =
      if a = b.swap then (d a.2 - d a.1) *
        (standardBraidLinearWeight a * d a.1 + standardBraidLinearWeight b * d a.2)
      else 0 := by
  simp only [standardReflectionLinearTerm, firstLeg_diagonal, diagonal_mul_diagonal, diagonal_mul, mul_diagonal,
    Matrix.add_apply, Matrix.sub_apply, Function.comp_apply, standardROneApply]
  by_cases h : a = b.swap
  · subst a
    simp [Prod.swap]
    ring
  · simp [h]

/-- The only nonzero pairings at a regular diagonal matrix pair opposite off-diagonal entries. -/
theorem standardReflectionLinearMatrix_diagonal_apply (d : I → K) (a b : I × I) :
    standardReflectionLinearMatrix (diagonal d) a b =
      if a = b.swap then (d a.2 - d a.1) * (2 * d (min a.1 a.2)) else 0 := by
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  rw [standardReflectionLinearMatrix, of_apply, standardReflectionLinearTerm_diagonal_apply]
  by_cases h : (i, j) = (l, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [Prod.swap_prod_mk, ite_true]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [standardBraidLinearWeight, hij, ne_of_lt hij, (ne_of_lt hij).symm,
        not_lt_of_gt hij, min_eq_left (le_of_lt hij)]
    · simp
    · simp [standardBraidLinearWeight, hji, ne_of_lt hji, (ne_of_lt hji).symm,
        not_lt_of_gt hji, min_eq_right (le_of_lt hji)]
  · have h' : (i, k) ≠ Prod.swap (j, l) := by
      intro hq
      obtain ⟨hi, hk⟩ := Prod.mk.inj (show (i, k) = (l, j) from hq)
      exact h (Prod.ext hi hk.symm)
    exact (ite_eq_right h').trans (ite_eq_right h).symm

/-- At a diagonal with distinct nonzero entries, the rank is the number of off-diagonal
coordinates. The characteristic-two exclusion controls the linear coefficient. -/
theorem standardReflectionLinearMatrix_diagonal_rank (d : I → K) (hd : ∀ i, d i ≠ 0)
    (hinj : Function.Injective d) (h2 : (2 : K) ≠ 0) :
    (standardReflectionLinearMatrix (diagonal d)).rank =
      Fintype.card {a : I × I // a.1 ≠ a.2} := by
  classical
  let w (a : I × I) := (d a.2 - d a.1) * (2 * d (min a.1 a.2))
  have hdiag : (standardReflectionLinearMatrix (diagonal d)).submatrix
      (Equiv.refl (I × I)) (Equiv.prodComm I I) = diagonal w := by
    ext i j
    simp [standardReflectionLinearMatrix_diagonal_apply, diagonal_apply, w]
  rw [← rank_submatrix _ (Equiv.refl (I × I)) (Equiv.prodComm I I), hdiag, rank_diagonal]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) ?_
  intro a
  simpa [w, h2, hd, sub_eq_zero, hinj.eq_iff] using (ne_comm (a := a.2) (b := a.1))

open scoped LaurentPolynomial
open LaurentPolynomial (T)

/-- Laurent-polynomial form of the standard braid. -/
noncomputable def standardLaurentBraid : Matrix (I × I) (I × I) K[T;T⁻¹] :=
  of fun a b =>
    (if a = b.swap then (if b.1 = b.2 then T 1 else 1) else 0) +
      if a = b then (if b.1 < b.2 then T 1 - T (-1) else 0) else 0

omit [Fintype I] in
theorem standardLaurentBraid_evaluate (q : Kˣ) :
    (standardLaurentBraid (K := K) (I := I)).map (LaurentPolynomial.eval₂ (RingHom.id K) q) =
      standardR (q : K) := by
  ext a b
  simp only [standardLaurentBraid, Matrix.map_apply, of_apply, standardR_apply]
  rw [show b.swap = (b.2, b.1) from rfl]
  split_ifs <;> simp [Units.val_inv_eq_inv_val]

/-- The invertible first-order deformation parameter `1 + ε`. -/
def standardSemiclassicalParameter (K : Type*) [Field K] : (TrivSqZeroExt K K)ˣ where
  val := (1, 1)
  inv := (1, -1)
  val_inv := TrivSqZeroExt.ext (by change (1 : K) * 1 = 1; simp)
    (by change (1 : K) * (-1) + 1 * 1 = 0; simp)
  inv_val := TrivSqZeroExt.ext (by change (1 : K) * 1 = 1; simp)
    (by change (1 : K) * 1 + (-1) * 1 = 0; simp)

private theorem dualMatrix_fst_mul {J : Type*} [Fintype J]
    (X Y : Matrix J J (TrivSqZeroExt K K)) :
    (X * Y).map TrivSqZeroExt.fst = X.map TrivSqZeroExt.fst * Y.map TrivSqZeroExt.fst := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]

private theorem dualMatrix_snd_mul {J : Type*} [Fintype J]
    (X Y : Matrix J J (TrivSqZeroExt K K)) :
    (X * Y).map TrivSqZeroExt.snd =
      X.map TrivSqZeroExt.fst * Y.map TrivSqZeroExt.snd +
        X.map TrivSqZeroExt.snd * Y.map TrivSqZeroExt.fst := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, TrivSqZeroExt.snd_sum,
    TrivSqZeroExt.snd_mul, Finset.sum_add_distrib, smul_eq_mul, op_smul_eq_smul]
  simp [mul_comm]

private theorem dualMatrix_snd_sub {J : Type*} (X Y : Matrix J J (TrivSqZeroExt K K)) :
    (X - Y).map TrivSqZeroExt.snd = X.map TrivSqZeroExt.snd - Y.map TrivSqZeroExt.snd := by
  ext i j
  simp

/-- Evaluating the actual Laurent reflection relation at q = 1 + ε, ε² = 0,
produces the semiclassical matrix before the reindexing of entries. -/
theorem standardReflectionLinearTerm_eq_dual_part (L : Matrix I I K) :
    let ev := LaurentPolynomial.eval₂ (TrivSqZeroExt.inlHom K K) (standardSemiclassicalParameter K)
    let R := (standardLaurentBraid (K := K) (I := I)).map ev
    let X := (Reflection.firstLeg L).map (TrivSqZeroExt.inlHom K K)
    (R * X * R * X - X * R * X * R).map TrivSqZeroExt.snd =
      standardReflectionLinearTerm L := by
  dsimp only
  let ev := LaurentPolynomial.eval₂ (TrivSqZeroExt.inlHom K K) (standardSemiclassicalParameter K)
  let R := (standardLaurentBraid (K := K) (I := I)).map ev
  let X := (Reflection.firstLeg L).map (TrivSqZeroExt.inlHom K K)
  change (R * X * R * X - X * R * X * R).map TrivSqZeroExt.snd = _
  have hfstParam : ((↑(standardSemiclassicalParameter K) : TrivSqZeroExt K K)).fst = 1 := rfl
  have hsndParam : ((↑(standardSemiclassicalParameter K) : TrivSqZeroExt K K)).snd = 1 := rfl
  have hfstDiff : ((↑(standardSemiclassicalParameter K) : TrivSqZeroExt K K) -
      ↑((standardSemiclassicalParameter K)⁻¹)).fst = 0 := by
    change (1 : K) - 1 = 0
    exact sub_self 1
  have hsndDiff : ((↑(standardSemiclassicalParameter K) : TrivSqZeroExt K K) -
      ↑((standardSemiclassicalParameter K)⁻¹)).snd = 2 := by
    change (1 : K) - (-1) = 2
    ring
  have hfR : R.map TrivSqZeroExt.fst = standardR (1 : K) := by
    ext a b
    simp only [R, ev, standardLaurentBraid, Matrix.map_apply, of_apply, standardROneApply]
    split_ifs <;> simp only [map_add, map_one, map_zero, map_sub,
      LaurentPolynomial.eval₂_T, zpow_one, zpow_neg, TrivSqZeroExt.fst_add, hfstParam, hfstDiff,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.fst_one, add_zero, zero_add]
  have hsR : R.map TrivSqZeroExt.snd = diagonal standardBraidLinearWeight := by
    ext a b
    simp only [R, ev, standardLaurentBraid, Matrix.map_apply, Matrix.of_apply, map_add,
      diagonal_apply, standardBraidLinearWeight]
    by_cases h : a = b
    · subst a
      rcases b with ⟨i,j⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hn : (i,j) ≠ (i,j).swap := fun e => (ne_of_lt hij) (Prod.mk.inj e).1
        simp only [hn, ne_of_lt hij, ite_true, ite_false, hij,
          map_zero, map_sub, LaurentPolynomial.eval₂_T, zpow_one, zpow_neg, hsndDiff, zero_add]
      · simp only [Prod.swap_prod_mk, ite_true, lt_irrefl, ite_false,
          map_zero, LaurentPolynomial.eval₂_T, zpow_one, hsndParam, add_zero]
      · have hn : (i,j) ≠ (i,j).swap := fun e => (ne_of_gt hji) (Prod.mk.inj e).1
        simp only [hn, ite_true, ite_false, ne_of_gt hji, not_lt_of_gt hji,
          map_zero, TrivSqZeroExt.snd_zero, add_zero]
    · simp only [h, ite_false]
      split_ifs with hs he
      · exfalso
        exact h (hs.trans (by rcases b with ⟨i,j⟩; simp_all))
      · simp only [map_one, map_zero, add_zero, TrivSqZeroExt.snd_one]
      · simp only [map_zero, add_zero, TrivSqZeroExt.snd_zero]
  have hfX : X.map TrivSqZeroExt.fst = Reflection.firstLeg L := by ext; simp [X]
  have hsX : X.map TrivSqZeroExt.snd = 0 := by ext; simp [X]
  simp only [dualMatrix_snd_sub, dualMatrix_snd_mul, dualMatrix_fst_mul, hfR, hsR, hfX, hsX,
    mul_zero, zero_mul, zero_add, add_zero, add_mul, standardReflectionLinearTerm]
  congr 1 <;> exact add_comm _ _

end QuantumCharacteristicIdentities
