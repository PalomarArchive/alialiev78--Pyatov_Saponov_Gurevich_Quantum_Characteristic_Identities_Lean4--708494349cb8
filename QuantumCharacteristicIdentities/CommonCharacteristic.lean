module

public import QuantumCharacteristicIdentities.CharacteristicLift
public import QuantumCharacteristicIdentities.MatrixNewton
public import QuantumCharacteristicIdentities.TopOverlap

/-! # The characteristic identity with the Newton coefficients -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Polynomial
open scoped Polynomial BigOperators QuantumCharacteristicIdentities

variable {K A I J : Type*} [Field K] [Ring A] [Algebra K A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [Fintype J] [DecidableEq I] in
private theorem liftFirst_map_constant (L : Matrix I I A) :
    (Trace.liftFirst L : Matrix (I × J) (I × J) A).map C = Trace.liftFirst (L.map C) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [Trace.liftFirst, h]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem scalarColumn_map_constant (u : I × J → K) :
    (Trace.scalarColumn u : Matrix (I × J) Unit A).map C =
      (Trace.scalarColumn u : Matrix (I × J) Unit A[X]) := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem scalarRow_map_constant (v : I × J → K) :
    (Trace.scalarRow v : Matrix Unit (I × J) A).map C =
      (Trace.scalarRow v : Matrix Unit (I × J) A[X]) := rfl

/-- The characteristic identity holds with the actual contracted minors
of the tensor system. The alternating tensor and its shifted covector are
over the base field, and the shifted overlap is invertible. -/
theorem cayleyHamilton_of_tensorSystem {n : ℕ} (q : K) (hq : q ≠ 0)
    (s : Hecke.System K (Matrix (I × J) (I × J) A) (q ^ 2) n) (L : Matrix I I A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) (Trace.liftFirst L))
    (hre : let M : Matrix (I × J) (I × J) A := Trace.liftFirst L
      s.T 0 * M * s.T 0 * M = M * s.T 0 * M * s.T 0)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0)
    (u v : I × J → K) (hvu : ∑ t, v t * u t = 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) A) =
      Hecke.antisymmetrizer s.T (q ^ 2) (n + 1))
    (vshift : J × I → K)
    (hoverlap : IsUnit (Trace.shiftedRow vshift * Trace.unshiftedColumn u : Matrix I I K)) :
    let σ := contractedCharacteristicCoefficient q s (Trace.liftFirst L)
      (Trace.scalarColumn u) (Trace.scalarRow v)
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar I (σ (n + 1 - i))) = 0 := by
  let L₁ : Matrix (I × J) (I × J) A := Trace.liftFirst L
  have hn (k : ℕ) (hk : k < n + 1) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [show Hecke.geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k
      from (qInteger_succ_mul_pow q hq k).symm, qInteger]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hw _ (by omega) (by omega)))
      (pow_ne_zero _ hq)
  dsimp only
  refine cayleyHamilton_of_shiftedCaps q (constantPolynomialSystem s) L ?_ ?_ hn
    u v hvu ?_ vshift hoverlap _ ?_
  · simpa only [L₁, liftFirst_map_constant] using constantPolynomialSystem_commute s L₁ hL
  · simpa only [L₁, liftFirst_map_constant] using constantPolynomialSystem_reflection s L₁ hre
  · rw [constantPolynomialSystem_projector, ← hP, Matrix.map_mul, scalarColumn_map_constant,
      scalarRow_map_constant]
  · simpa only [L₁, liftFirst_map_constant, scalarColumn_map_constant, scalarRow_map_constant] using
      characteristicWord_scalar_contraction_lift q hq s L₁ hL hw
        (Trace.scalarColumn u) (Trace.scalarRow v) (Trace.scalar_row_column_eq_one _ _ hvu) hP

/-- Characteristic identity with the alternating cap placements of an even
Hecke tensor system. The following antisymmetrizer being zero supplies the
invertibility of the overlap. -/
theorem cayleyHamilton_of_vanishing_next {n : ℕ} (q : K) (hq : q ≠ 0)
    (s : Hecke.System K (Matrix (I × J) (I × J) A) (q ^ 2) n) (L : Matrix I I A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) (Trace.liftFirst L))
    (hre : let M : Matrix (I × J) (I × J) A := Trace.liftFirst L
      s.T 0 * M * s.T 0 * M = M * s.T 0 * M * s.T 0)
    (hw : ∀ j, 0 < j → j ≤ n + 2 → newtonWeight q j ≠ 0)
    (u v : I × J → K) (hvu : ∑ t, v t * u t = 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) A) =
      Hecke.antisymmetrizer s.T (q ^ 2) (n + 1))
    (u' v' : J × I → K)
    (t : Hecke.System K (Matrix ((I × J) × I) ((I × J) × I) K) (q ^ 2) (n + 1))
    (hnext : Hecke.antisymmetrizer t.T (q ^ 2) (n + 2) = 0)
    (hPt : Hecke.antisymmetrizer t.T (q ^ 2) (n + 1) =
      Trace.unshiftedColumn u * Trace.unshiftedRow v)
    (hQt : Hecke.antisymmetrizer (t.shift 1).T (q ^ 2) (n + 1) =
      Trace.shiftedColumn u' * Trace.shiftedRow v') :
    let σ := contractedCharacteristicCoefficient q s (Trace.liftFirst L)
      (Trace.scalarColumn u) (Trace.scalarRow v)
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar I (σ (n + 1 - i))) = 0 := by
  have hn (k : ℕ) (hk : k < n + 2) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [show Hecke.geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k
      from (qInteger_succ_mul_pow q hq k).symm, qInteger]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hw _ (by omega) (by omega)))
      (pow_ne_zero _ hq)
  have hunit := t.isUnit_top_overlap (pow_ne_zero _ hq) hn hnext
    (Trace.unshiftedColumn u) (Trace.shiftedColumn u')
    (Trace.unshiftedRow v) (Trace.shiftedRow v')
    (Trace.unshiftedRow_unshiftedColumn u v hvu) hPt hQt
  exact cayleyHamilton_of_tensorSystem q hq s L hL hre (fun j hj hj' => hw j hj (by omega))
    u v hvu hP v' hunit

end QuantumCharacteristicIdentities
