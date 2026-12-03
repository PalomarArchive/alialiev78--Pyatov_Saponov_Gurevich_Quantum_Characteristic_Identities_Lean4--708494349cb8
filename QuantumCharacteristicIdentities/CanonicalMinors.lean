module

public import QuantumCharacteristicIdentities.MatrixNewton

/-! # Quantum minors as contractions with a single scalar matrix -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators
open BraidWord

variable {K A D : Type*} [Field K] [Ring A] [Algebra K A]
  [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- Contracting against a scalar column and row is the weighted trace
with their outer product as weight. -/
theorem matrixContraction_eq_weighted (u v : D → K) (M : Matrix D D A) :
    matrixContraction u v M =
      Trace.weighted (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D K) M := by
  change (Trace.scalarRow v * M * Trace.scalarColumn u : Matrix Unit Unit A) () () = _
  simp only [Trace.weighted, Trace.scalarRow, Trace.scalarColumn, Matrix.mul_apply,
    Finset.sum_mul, Finset.univ_unique, Finset.sum_singleton,
    Algebra.algebraMap_self, RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, mul_assoc (algebraMap K A (u j))]
  exact (Algebra.commutes (u j) _).symm

/-- The quantum minor defined directly using the scalar top projector.
Its value is independent of the choice of normalized top tensors. -/
def canonicalMatrixMinor (q : K) (p : ℕ) (r : ℕ → Matrix D D A) (P : Matrix D D K)
    (j : ℕ) : A :=
  if j = 0 then 1 else minorNormalization q p j • Trace.weighted P (ascending r 0 j ^ j)

theorem canonicalMatrixMinor_eq (q : K) (p : ℕ) (r : ℕ → Matrix D D A) (P : Matrix D D K)
    (u v : D → K) (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D K) = P) :
    canonicalMatrixMinor q p r P = matrixMinor q p r u v := by
  funext j
  rw [canonicalMatrixMinor, matrixMinor, matrixContraction_eq_weighted, hP]

end QuantumCharacteristicIdentities
