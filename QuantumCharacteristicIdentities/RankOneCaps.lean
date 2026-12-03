module

public import QuantumCharacteristicIdentities.EvenRankDimension
public import QuantumCharacteristicIdentities.Trace
public import QuantumCharacteristicIdentities.ShiftedCaps
public import QuantumCharacteristicIdentities.TopTrace
import Mathlib.Algebra.BigOperators.Fin

/-! # A normalized tensor and covector from a rank-one projector -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K D : Type*} [Field K] [Fintype D] [DecidableEq D]

/-- A rank-one matrix projector supplies the normalized alternating cap
used by the characteristic identities. -/
theorem matrixRankOne_normalized_caps (P : Matrix D D K) (hP : P * P = P)
    (hrank : Module.finrank K (LinearMap.range P.mulVecLin) = 1) :
    ∃ u v : D → K, (∑ k, v k * u k = 1) ∧
      (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D K) = P := by
  have hs : ∃ (F : Matrix D (Fin (Module.finrank K (LinearMap.range P.mulVecLin))) K)
    (G : Matrix (Fin (Module.finrank K (LinearMap.range P.mulVecLin))) D K),
      G * F = 1 ∧ F * G = P := matrix_idempotent_split P hP
  rw [hrank] at hs
  obtain ⟨F, G, hGF, hFG⟩ := hs
  refine ⟨fun i => F i 0, fun j => G 0 j, ?_, ?_⟩
  · have eq := congrArg (fun M : Matrix (Fin 1) (Fin 1) K => M 0 0) hGF
    simpa only [Matrix.mul_apply, Matrix.one_apply_eq] using eq
  · apply Matrix.ext
    intro i j
    have eq := congrArg (fun M : Matrix D D K => M i j) hFG
    simpa [Trace.scalarColumn, Trace.scalarRow, Matrix.mul_apply] using eq

section TensorPlacements

variable {I J A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra K A]

omit [Fintype D] [DecidableEq D] in
theorem normalizedCaps_map (u v : D → K) :
    (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D A) =
      Trace.mapScalar (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D K) := by
  apply Matrix.ext
  intro i j
  simp [Trace.scalarColumn, Trace.scalarRow, Matrix.mul_apply, Trace.mapScalar, ← map_mul]

/-- An operator on the last block, with the first index left free. -/
def liftLast (P : Matrix J J K) : Matrix (I × J) (I × J) K :=
  fun a b => if a.1 = b.1 then P a.2 b.2 else 0

theorem liftLast_eq_cap_product (u v : I × J → K) :
    liftLast (I := I) (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) K) =
      Trace.insertTop u * Trace.removeTop v := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases h : a = b
  · subst b
    simp [liftLast, Trace.scalarColumn, Trace.scalarRow, Trace.insertTop, Trace.removeTop,
      Matrix.mul_apply, ite_mul, mul_ite]
  · simp [liftLast, Trace.insertTop, Trace.removeTop, Matrix.mul_apply, ite_mul, mul_ite, h]

theorem liftFirst_eq_unshifted_cap_product (u v : I × J → K) :
    Trace.liftFirst (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) K) =
      (Trace.unshiftedColumn u * Trace.unshiftedRow v : Matrix ((I × J) × I) ((I × J) × I) K) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases h : a = b
  · subst b
    simp [Trace.liftFirst, Trace.scalarColumn, Trace.scalarRow, Trace.unshiftedColumn,
      Trace.unshiftedRow, Matrix.mul_apply, ite_mul, mul_ite]
  · simp [Trace.liftFirst, Trace.unshiftedColumn, Trace.unshiftedRow, Matrix.mul_apply,
      ite_mul, mul_ite, h]

end TensorPlacements

end QuantumCharacteristicIdentities
