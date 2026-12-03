module

public import QuantumCharacteristicIdentities.RTTAntipode
public import QuantumCharacteristicIdentities.RTTInvertibleHopf
public import QuantumCharacteristicIdentities.WeightProducts

/-! # Hopf structure on the inverse-adjoined RTT algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT.Invertible

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- The inverse-adjoined RTT algebra carries its Hopf structure when the
two closed trace weights have nonzero scalar product. -/
abbrev hopfAlgebra (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) :
    HopfAlgebra F (Algebra R) := by
  let S := antipode R inv ν hν hLeft hRight hCB
  have hT : Trace.antipodeEntries S (generators R) = inverses R := by
    ext i j
    change (S (generators R i j)).unop = _
    rw [show S (generators R i j) = _ from antipode_generators R inv ν hν hLeft hRight hCB i j]
    rfl
  have hU : Trace.antipodeEntries S (inverses R) = twiceMatrix R inv ν := by
    ext i j
    change (S (inverses R i j)).unop = _
    rw [show S (inverses R i j) = _ from antipode_inverses R inv ν hν hLeft hRight hCB i j]
    rfl
  refine hopfAlgebraOfAntihom R S hT ?_ ?_
  · rw [hU]
    exact (transpose_twiceMatrix_products R inv ν hν hLeft hRight hCB).1
  · rw [hU]
    exact (transpose_twiceMatrix_products R inv ν hν hLeft hRight hCB).2

/-- The Hopf antipode of the generating matrix is the adjoined inverse. -/
theorem hopfAntipode_generators (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) (i j : I) :
    letI := hopfAlgebra R inv ν hν hLeft hRight hCB
    HopfAlgebra.antipode F (generators R i j) = inverses R i j := by
  change (antipode R inv ν hν hLeft hRight hCB (generators R i j)).unop = _
  rw [antipode_generators, MulOpposite.unop_op]

/-- On inverse generators, the Hopf antipode is the doubled antipode
matrix obtained from the two quantum trace weights. -/
theorem hopfAntipode_inverses (R inv : Matrix (I × I) (I × I) F) (ν : F) (hν : ν ≠ 0)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hCB : Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv = ν • 1) (i j : I) :
    letI := hopfAlgebra R inv ν hν hLeft hRight hCB
    HopfAlgebra.antipode F (inverses R i j) = twiceMatrix R inv ν i j := by
  change (antipode R inv ν hν hLeft hRight hCB (inverses R i j)).unop = _
  rw [antipode_inverses, MulOpposite.unop_op]

/-- The even trace normalization of (2.24) supplies the nonzero scalar
product of the two weights required by the Hopf construction. -/
abbrev hopfAlgebra_of_evenTrace (q : F) (hq : q ≠ 0) (p : ℕ) (hp : 0 < p)
    (R inv : Matrix (I × I) (I × I) F)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (hBraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (htrace : Matrix.trace (Trace.weightOfInverse inv) = qInteger q p / q ^ p) :
    HopfAlgebra F (Algebra R) := by
  let S := R - (q - q⁻¹) • 1
  have hRS : R * S = 1 := by
    dsimp only [S]
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, hquad, add_sub_cancel_right]
  have hSR : S * R = 1 := by
    dsimp only [S]
    rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, hquad, add_sub_cancel_right]
  have hCB := (Trace.weights_product_eq_inverse_power q hq p hp R S inv hRS hSR
    hLeft hRight hBraid rfl htrace).2
  exact hopfAlgebra R inv ((q⁻¹ ^ 2) ^ p) (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hq)))
    hLeft hRight hCB

end QuantumCharacteristicIdentities.RTT.Invertible
