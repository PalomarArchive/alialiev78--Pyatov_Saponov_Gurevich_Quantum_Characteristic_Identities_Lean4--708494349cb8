module

public import QuantumCharacteristicIdentities.Trace

/-! # Rectangular contractions on shifted tensor legs -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K A I J : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [DecidableEq I]

/-- Contract a tensor on the first block, leaving the last leg free. -/
def unshiftedRow (v : I × J → K) : Matrix I ((I × J) × I) A :=
  fun i a => if i = a.2 then algebraMap K A (v a.1) else 0

/-- Append a free leg to the tensor on the first block. -/
def unshiftedColumn (u : I × J → K) : Matrix ((I × J) × I) I A :=
  fun a i => if a.2 = i then algebraMap K A (u a.1) else 0

/-- Contract a tensor on the last block, leaving the first leg free. -/
def shiftedRow (v : J × I → K) : Matrix I ((I × J) × I) A :=
  fun i a => if i = a.1.1 then algebraMap K A (v (a.1.2, a.2)) else 0

/-- Prepend a free leg to the tensor on the last block. -/
def shiftedColumn (u : J × I → K) : Matrix ((I × J) × I) I A :=
  fun a i => if a.1.1 = i then algebraMap K A (u (a.1.2, a.2)) else 0

theorem shiftedRow_liftFirst [Fintype I] [Fintype J] [DecidableEq J]
    (v : J × I → K) (X : Matrix I I A) :
    shiftedRow v * liftFirst (liftFirst X) = X * shiftedRow v := by
  ext i ⟨⟨a, j⟩, b⟩
  simp [Matrix.mul_apply, shiftedRow, liftFirst, Fintype.sum_prod_type, ite_mul, mul_ite,
    Algebra.commutes (v (j, b)) (X i a)]

theorem shiftedRow_mapScalar (v : J × I → K) :
    (shiftedRow v : Matrix I ((I × J) × I) A) = mapScalar (shiftedRow (A := K) v) := by
  ext i a
  by_cases h : i = a.1.1 <;> simp [shiftedRow, mapScalar, h]

theorem unshiftedColumn_mapScalar (u : I × J → K) :
    (unshiftedColumn u : Matrix ((I × J) × I) I A) = mapScalar (unshiftedColumn (A := K) u) := by
  ext i a
  by_cases h : i.2 = a <;> simp [unshiftedColumn, mapScalar, h]

theorem shiftedRow_mul_unshiftedColumn_mapScalar [Fintype I] [Fintype J]
    (v : J × I → K) (u : I × J → K) :
    (shiftedRow v * unshiftedColumn u : Matrix I I A) =
      mapScalar (shiftedRow (A := K) v * unshiftedColumn (A := K) u) := by
  rw [shiftedRow_mapScalar (A := A), unshiftedColumn_mapScalar (A := A)]
  exact (Matrix.map_mul (f := algebraMap K A)).symm

theorem shiftedRow_mul_unshiftedColumn_isUnit [Fintype I] [Fintype J]
    (v : J × I → K) (u : I × J → K)
    (h : IsUnit (shiftedRow v * unshiftedColumn u : Matrix I I K)) :
    IsUnit (shiftedRow v * unshiftedColumn u : Matrix I I A) := by
  rw [shiftedRow_mul_unshiftedColumn_mapScalar]
  exact h.map ((algebraMap K A).mapMatrix)

theorem mapScalar_commute_matrixScalar [Fintype I] (M : Matrix I I K) (a : A) :
    Commute (mapScalar M) (Matrix.scalar I a) := by
  apply Commute.symm
  rw [Matrix.scalar_commute_iff]
  ext i j
  exact (Algebra.commutes (M i j) a).symm

theorem shiftedRow_mul_unshiftedColumn_commute_scalar [Fintype I] [Fintype J]
    (v : J × I → K) (u : I × J → K) (a : A) :
    Commute (shiftedRow v * unshiftedColumn u) (Matrix.scalar I a) := by
  rw [shiftedRow_mul_unshiftedColumn_mapScalar]
  exact mapScalar_commute_matrixScalar _ a

theorem unshiftedRow_unshiftedColumn [Fintype I] [Fintype J]
    (u v : I × J → K) (h : ∑ j, v j * u j = 1) :
    unshiftedRow v * unshiftedColumn u = (1 : Matrix I I A) := by
  ext i a
  have h' : ∑ j, algebraMap K A (v j * u j) = 1 := by rw [← map_sum, h, map_one]
  by_cases hi : i = a
  · subst a
    simpa [Matrix.mul_apply, Matrix.one_apply, unshiftedRow, unshiftedColumn, Fintype.sum_prod_type,
      ite_mul, mul_ite, ← map_mul] using h'
  · simp [Matrix.mul_apply, unshiftedRow, unshiftedColumn, Fintype.sum_prod_type,
      ite_mul, mul_ite, hi]

theorem shiftedRow_shiftedColumn [Fintype I] [Fintype J]
    (u v : J × I → K) (h : ∑ j, v j * u j = 1) :
    shiftedRow v * shiftedColumn u = (1 : Matrix I I A) := by
  ext i a
  have h' : ∑ j, algebraMap K A (v j * u j) = 1 := by rw [← map_sum, h, map_one]
  by_cases hi : i = a
  · subst a
    simpa [Matrix.mul_apply, Matrix.one_apply, shiftedRow, shiftedColumn, Fintype.sum_prod_type,
      ite_mul, mul_ite, ← map_mul] using h'
  · simp [Matrix.mul_apply, shiftedRow, shiftedColumn, Fintype.sum_prod_type,
      ite_mul, mul_ite, hi]

end QuantumCharacteristicIdentities.Trace
