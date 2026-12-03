module

public import QuantumCharacteristicIdentities.TopTrace

/-! # The complementary quantum trace

The B matrix of the 1997 paper is obtained by reversing the two tensor
coordinates and transposing the closedness matrix. This gives the first-leg
Markov identity and the second Levi-Civita contraction in (2.23)–(2.24).
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K A I J : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- Simultaneously reverse the input and output tensor coordinates. -/
def flipLegs (R : Matrix (I × I) (I × I) A) : Matrix (I × I) (I × I) A :=
  R.submatrix (Equiv.prodComm I I) (Equiv.prodComm I I)

theorem flipLegs_mul [Fintype I] (R S : Matrix (I × I) (I × I) A) :
    flipLegs R * flipLegs S = flipLegs (R * S) :=
  Matrix.submatrix_mul_equiv R S (Equiv.prodComm I I) (Equiv.prodComm I I) (Equiv.prodComm I I)

theorem flipLegs_one [DecidableEq I] :
    flipLegs (1 : Matrix (I × I) (I × I) A) = 1 :=
  Matrix.submatrix_one_equiv (Equiv.prodComm I I)

omit [CommSemiring K] in
theorem firstTransposeUnbraided_flipLegs (R : Matrix (I × I) (I × I) K) :
    firstTransposeUnbraided (flipLegs R) = flipLegs (firstTransposeUnbraided R).transpose := rfl

/-- The weighted trace over the first tensor coordinate. -/
def partial₁ [Fintype I] (B : Matrix I I K) (M : Matrix (I × I) (I × I) A) :
    Matrix I I A :=
  partial₂ B (flipLegs M)

/-- The other contraction of the inverse of the partial transpose. -/
def rightWeightOfInverse [Fintype I] (inv : Matrix (I × I) (I × I) K) : Matrix I I K :=
  fun a b => ∑ k, inv (k, k) (a, b)

theorem rightWeightOfInverse_eq_weightOfInverse [Fintype I]
    (inv : Matrix (I × I) (I × I) K) :
    rightWeightOfInverse inv = weightOfInverse (flipLegs inv.transpose) := rfl

/-- The first-leg identity in (2.24). -/
theorem partial₁_R_eq_one_of_closed [Fintype I] [DecidableEq I]
    (R inv : Matrix (I × I) (I × I) K) (hInv : inv * firstTransposeUnbraided R = 1) :
    partial₁ (rightWeightOfInverse inv) (mapScalar R : Matrix (I × I) (I × I) A) = 1 := by
  rw [rightWeightOfInverse_eq_weightOfInverse]
  change partial₂ (weightOfInverse (flipLegs inv.transpose)) (mapScalar (flipLegs R)) =
    (1 : Matrix I I A)
  apply partial₂_R_eq_one_of_closed
  rw [firstTransposeUnbraided_flipLegs, flipLegs_mul, ← Matrix.transpose_mul, hInv,
    Matrix.transpose_one, flipLegs_one]

/-- The Markov equation for the first-leg trace uniquely determines B. -/
theorem rightWeightOfInverse_eq_of_markov [Fintype I] [DecidableEq I]
    (R inv : Matrix (I × I) (I × I) K) (hInv : firstTransposeUnbraided R * inv = 1)
    (B : Matrix I I K) (hB : partial₁ B R = 1) :
    rightWeightOfInverse inv = B := by
  rw [rightWeightOfInverse_eq_weightOfInverse]
  apply weightOfInverse_eq_of_markov (flipLegs R) _ _ B hB
  rw [firstTransposeUnbraided_flipLegs, flipLegs_mul, ← Matrix.transpose_mul, hInv,
    Matrix.transpose_one, flipLegs_one]

/-- The tensor formula for B contracts every coordinate except the last. -/
def rightTopWeight [Fintype J] (u v : J × I → K) : Matrix I I K :=
  topWeight (u ∘ Prod.swap) (v ∘ Prod.swap)

theorem trace_rightTopWeight [Fintype I] [Fintype J] (u v : J × I → K)
    (h : ∑ t, v t * u t = 1) : Matrix.trace (rightTopWeight u v) = 1 := by
  apply trace_topWeight
  exact ((Equiv.prodComm I J).sum_comp (fun t => v t * u t)).trans h

section Field

variable {F : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The first-leg weight from the normalized top tensor, with the projector
compression (2.18) written in the reversed order of the tensor coordinates. -/
theorem rightWeightOfInverse_eq_inv_smul_rightTopWeight
    (R inv : Matrix (I × I) (I × I) F) (hInv : firstTransposeUnbraided R * inv = 1)
    (u v : J × I → F) (z : F) (hz : z ≠ 0) (h : ∑ t, v t * u t = 1)
    (hcompress : let P := insertTop (u ∘ Prod.swap) * removeTop (v ∘ Prod.swap)
      P * firstTwo (flipLegs R) * P = z • P) :
    rightWeightOfInverse inv = z⁻¹ • rightTopWeight u v := by
  apply rightWeightOfInverse_eq_of_markov R inv hInv
  change partial₂ (z⁻¹ • topWeight (u ∘ Prod.swap) (v ∘ Prod.swap)) (flipLegs R) = 1
  have h' : ∑ t : I × J, (v ∘ Prod.swap) t * (u ∘ Prod.swap) t = 1 :=
    ((Equiv.prodComm I J).sum_comp (fun t => v t * u t)).trans h
  rw [partial₂_scale_weight, partial₂_topWeight_eq_smul_one _ _ _ z h' hcompress,
    smul_smul, inv_mul_cancel₀ hz, one_smul]

end Field

end QuantumCharacteristicIdentities.Trace
