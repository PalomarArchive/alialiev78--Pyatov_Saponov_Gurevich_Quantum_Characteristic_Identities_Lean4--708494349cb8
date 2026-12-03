module

public import QuantumCharacteristicIdentities.RTTInvertible
public import QuantumCharacteristicIdentities.RTTConventions
public import QuantumCharacteristicIdentities.WeightProducts

/-! # The antipode of the invertible RTT algebra

The inverse matrix is the antipode on the original RTT generators.
The two closedness weights identify its second iterate and supply
the inverse relations needed on the opposite algebra.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT.Invertible

open scoped BigOperators

variable {K I A : Type*} [CommRing K] [Fintype I] [DecidableEq I]
  [Ring A] [_root_.Algebra K A]

/-- Send each coefficient into the opposite algebra. -/
def opEntries {D : Type*} (M : Matrix D D A) : Matrix D D Aᵐᵒᵖ :=
  M.map MulOpposite.op

private theorem opEntries_mul_of_commute {D : Type*} [Fintype D] (M N : Matrix D D A)
    (h : ∀ i j k l, Commute (M i j) (N k l)) :
    opEntries (M * N) = opEntries M * opEntries N := by
  ext i j
  simp only [opEntries, Matrix.map_apply, Matrix.mul_apply, Finset.op_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← MulOpposite.op_mul, (h i k k j).eq]

private theorem opEntries_mul_eq_one {X Y : Matrix I I A}
    (h : Y.transpose * X.transpose = 1) : opEntries X * opEntries Y = 1 := by
  ext i j
  have he := congrArg (fun M : Matrix I I A => MulOpposite.op (M j i)) h
  by_cases h' : i = j
  · subst j
    simpa [opEntries, Matrix.mul_apply, Matrix.one_apply] using he
  · simpa [opEntries, Matrix.mul_apply, Matrix.one_apply, h', Ne.symm h'] using he

/-- The matrix inverse satisfies RTT after mapping its coefficients into
the opposite algebra. -/
theorem inverse_satisfies_op (R : Matrix (I × I) (I × I) K) (T U : Matrix I I A)
    (hT : RTT.Satisfies R T) (hTU : T * U = 1) (hUT : U * T = 1) :
    RTT.Satisfies R (opEntries U) := by
  let V : Matrix (I × I) (I × I) A := Trace.liftSecond U * Trace.liftFirst U
  have hRight : pairMatrix T T * V = 1 := by
    rw [pairMatrix_eq_liftFirst_mul_liftSecond]
    have h₂ : Trace.liftSecond T * Trace.liftSecond U = 1 := by
      rw [← Trace.liftSecond_mul, hTU, Trace.liftSecond_one]
    have h₁ : (Trace.liftFirst T * Trace.liftFirst U : Matrix (I × I) (I × I) A) = 1 := by
      rw [← Trace.liftFirst_mul, hTU, Trace.liftFirst_one]
    change (Trace.liftFirst T * Trace.liftSecond T) * (Trace.liftSecond U * Trace.liftFirst U) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Trace.liftSecond T), h₂, Matrix.one_mul, h₁]
  have hLeft : V * pairMatrix T T = 1 := by
    rw [pairMatrix_eq_liftFirst_mul_liftSecond]
    have h₁ : (Trace.liftFirst U * Trace.liftFirst T : Matrix (I × I) (I × I) A) = 1 := by
      rw [← Trace.liftFirst_mul, hUT, Trace.liftFirst_one]
    have h₂ : Trace.liftSecond U * Trace.liftSecond T = 1 := by
      rw [← Trace.liftSecond_mul, hUT, Trace.liftSecond_one]
    change (Trace.liftSecond U * Trace.liftFirst U) * (Trace.liftFirst T * Trace.liftSecond T) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Trace.liftFirst U), h₁, Matrix.one_mul, h₂]
  let E : (Matrix (I × I) (I × I) A)ˣ := ⟨pairMatrix T T, V, hRight, hLeft⟩
  have hV : Commute (Reflection.scalarMatrix R) V :=
    Commute.units_inv_right (u := E) hT
  have hpair : pairMatrix (opEntries U) (opEntries U) = opEntries V := by
    ext a b
    change MulOpposite.op (U a.1 b.1) * MulOpposite.op (U a.2 b.2) = MulOpposite.op (V a b)
    rw [← MulOpposite.op_mul]
    exact congrArg MulOpposite.op (liftSecond_mul_liftFirst_apply U U a b).symm
  have hscalar : opEntries (Reflection.scalarMatrix (A := A) R) =
      Reflection.scalarMatrix (A := Aᵐᵒᵖ) R := rfl
  change Reflection.scalarMatrix R * pairMatrix (opEntries U) (opEntries U) =
    pairMatrix (opEntries U) (opEntries U) * Reflection.scalarMatrix R
  rw [hpair, ← hscalar]
  have hc (i j k l : I × I) : Commute ((Reflection.scalarMatrix (A := A) R) i j) (V k l) :=
    Algebra.commutes (R i j) (V k l)
  rw [← opEntries_mul_of_commute (Reflection.scalarMatrix R) V hc,
    ← opEntries_mul_of_commute V (Reflection.scalarMatrix R) (fun i j k l => (hc k l i j).symm), hV.eq]

omit [DecidableEq I] in
private theorem transpose_scalar_mul (C : Matrix I I K) (X : Matrix I I A) :
    (Trace.mapScalar C * X).transpose = X.transpose * (Trace.mapScalar C : Matrix I I A).transpose := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Trace.mapScalar, Matrix.map_apply]
  exact Finset.sum_congr rfl fun k _ => Algebra.commutes (C j k) (X k i)

omit [DecidableEq I] in
private theorem transpose_mul_scalar (X : Matrix I I A) (C : Matrix I I K) :
    (X * Trace.mapScalar C).transpose = (Trace.mapScalar C : Matrix I I A).transpose * X.transpose := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Trace.mapScalar, Matrix.map_apply]
  exact Finset.sum_congr rfl fun k _ => (Algebra.commutes (C k i) (X j k)).symm

section Field

variable {F : Type*} [Field F] [_root_.Algebra F A]

/-- The candidate for the second antipode iterate on the matrix T. -/
def twiceMatrix (R inv : Matrix (I × I) (I × I) F) (ν : F) : Matrix I I (Algebra R) :=
  Trace.mapScalar (Trace.weightOfInverse inv) * generators R *
    Trace.mapScalar (ν⁻¹ • Trace.rightWeightOfInverse inv)

/-- The transpose of the second-iterate matrix is the inverse of the
transpose of the inverse generator matrix. -/
theorem transpose_twiceMatrix_products
    (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) :
    let S := inverses R
    let T₂ := twiceMatrix R inv ν
    T₂.transpose * S.transpose = 1 ∧ S.transpose * T₂.transpose = 1 := by
  let T := generators R
  let S := inverses R
  let C := Trace.weightOfInverse inv
  let B := Trace.rightWeightOfInverse inv
  let D := ν⁻¹ • B
  let C' := Trace.mapScalar (A := Algebra R) C
  let B' := Trace.mapScalar (A := Algebra R) B
  let D' := Trace.mapScalar (A := Algebra R) D
  have hRTT : Trace.SatisfiesRTT R T :=
    (RTT.satisfies_iff_unbraided R T).mp (generators_satisfy R)
  have hC : T.transpose * C'.transpose * S.transpose = C'.transpose :=
    Trace.transpose_mul_weight_mul_inverse_transpose R inv T S hRTT
      (generators_mul_inverses R) (inverses_mul_generators R) hLeft hRight
  have hB : S.transpose * B'.transpose * T.transpose = B'.transpose :=
    Trace.inverse_transpose_mul_rightWeight_mul_transpose R inv T S hRTT
      (generators_mul_inverses R) (inverses_mul_generators R) hLeft hRight
  have hscale : D'.transpose = ν⁻¹ • B'.transpose := by
    ext i j
    change algebraMap F (Algebra R) (ν⁻¹ * B j i) = ν⁻¹ • algebraMap F (Algebra R) (B j i)
    exact (map_mul (algebraMap F (Algebra R)) _ _).trans
      (Algebra.smul_def (R := F) (A := Algebra R) ν⁻¹ _).symm
  have hD : S.transpose * D'.transpose * T.transpose = D'.transpose := by
    rw [hscale]
    calc
      _ = (ν⁻¹ • (S.transpose * B'.transpose)) * T.transpose := by
        exact congrArg (· * T.transpose) (Matrix.mul_smul S.transpose ν⁻¹ B'.transpose)
      _ = ν⁻¹ • (S.transpose * B'.transpose * T.transpose) :=
        Matrix.smul_mul ν⁻¹ _ _
      _ = _ := congrArg (ν⁻¹ • ·) hB
  have hCD : C * D = 1 := by
    change C * (ν⁻¹ • B) = 1
    have hCB' : C * B = ν • 1 := hCB
    rw [Matrix.mul_smul, hCB', smul_smul, inv_mul_cancel₀ hν, one_smul]
  have htCD : D'.transpose * C'.transpose = 1 := by
    change (Trace.mapScalar D : Matrix I I (Algebra R)).transpose *
      (Trace.mapScalar C : Matrix I I (Algebra R)).transpose = 1
    rw [← transpose_scalar_mul, ← Trace.mapScalar_mul, hCD, Trace.mapScalar_one, Matrix.transpose_one]
  have ht : (twiceMatrix R inv ν).transpose = D'.transpose * T.transpose * C'.transpose := by
    change ((Trace.mapScalar C * T) * Trace.mapScalar D).transpose = _
    rw [transpose_mul_scalar, transpose_scalar_mul, Matrix.mul_assoc]
  dsimp only
  rw [ht]
  constructor
  · rw [Matrix.mul_assoc D'.transpose, Matrix.mul_assoc D'.transpose, hC, htCD]
  · rw [← Matrix.mul_assoc S.transpose, ← Matrix.mul_assoc S.transpose, hD, htCD]

theorem op_inverses_mul_op_twiceMatrix
    (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) :
    opEntries (inverses R) * opEntries (twiceMatrix R inv ν) = 1 :=
  opEntries_mul_eq_one (transpose_twiceMatrix_products R inv ν hν hLeft hRight hCB).1

theorem op_twiceMatrix_mul_op_inverses
    (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) :
    opEntries (twiceMatrix R inv ν) * opEntries (inverses R) = 1 :=
  opEntries_mul_eq_one (transpose_twiceMatrix_products R inv ν hν hLeft hRight hCB).2

/-- The antipode as an algebra homomorphism into the opposite algebra. -/
def antipode
    (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) :
    Algebra R →ₐ[F] (Algebra R)ᵐᵒᵖ :=
  lift R (opEntries (inverses R)) (opEntries (twiceMatrix R inv ν))
    (inverse_satisfies_op R (generators R) (inverses R) (generators_satisfy R)
      (generators_mul_inverses R) (inverses_mul_generators R))
    (op_inverses_mul_op_twiceMatrix R inv ν hν hLeft hRight hCB)
    (op_twiceMatrix_mul_op_inverses R inv ν hν hLeft hRight hCB)

@[simp] theorem antipode_generators
    (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) (i j : I) :
    antipode R inv ν hν hLeft hRight hCB (generators R i j) = MulOpposite.op (inverses R i j) :=
  lift_generators R _ _ _ _ _ i j

@[simp] theorem antipode_inverses
    (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) (i j : I) :
    antipode R inv ν hν hLeft hRight hCB (inverses R i j) = MulOpposite.op (twiceMatrix R inv ν i j) :=
  lift_inverses R _ _ _ _ _ i j

end Field

end QuantumCharacteristicIdentities.RTT.Invertible
