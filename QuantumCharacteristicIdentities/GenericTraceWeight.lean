module

public import QuantumCharacteristicIdentities.CanonicalTensorSystem
public import QuantumCharacteristicIdentities.WeightProducts

/-! # Trace normalization for a closed even Hecke symmetry -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I] [Fintype J]

/-- Ordinary partial trace over the last block of a scalar matrix. -/
def leftProjectorWeight (P : Matrix (I × J) (I × J) K) : Matrix I I K :=
  fun i j => ∑ t, P (i, t) (j, t)

omit [Fintype I] [DecidableEq I] in
theorem leftProjectorWeight_cap (u v : I × J → K) :
    leftProjectorWeight (Trace.scalarColumn u * Trace.scalarRow v : Matrix _ _ K) =
      Trace.topWeight u v := by
  ext i j
  simp [leftProjectorWeight, Trace.topWeight, Trace.scalarColumn, Trace.scalarRow,
    Matrix.mul_apply]

omit [DecidableEq I] in
theorem trace_leftProjectorWeight (P : Matrix (I × J) (I × J) K) :
    Matrix.trace (leftProjectorWeight P) = Matrix.trace P := by
  simp only [Matrix.trace, Matrix.diag_apply, leftProjectorWeight, Fintype.sum_prod_type]

/-- The left weight in (2.23) is a normalized partial trace of the
canonical top projector. Equation (2.24) follows by tracing that formula. -/
theorem tensorTraceWeight_normalization {q : K} (hq : q ≠ 0) (p : ℕ)
    (R inv : Matrix (I × I) (I × I) K)
    (hInv : inv * Trace.firstTransposeUnbraided R = 1)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0)
    (hweight : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0) :
    let γ := qInteger q (p + 1) / q ^ (p + 1)
    Trace.weightOfInverse inv = γ • leftProjectorWeight (tensorTopProjector R q p) ∧
      Matrix.trace (Trace.weightOfInverse inv) = γ ∧
      Matrix.trace (Trace.rightWeightOfInverse inv) = γ := by
  let s := newtonTensorSystem q hq R p hquad hbraid
  have hclosed : IsUnit (Trace.firstTransposeUnbraided R) :=
    isUnit_iff_exists_inv'.mpr ⟨inv, hInv⟩
  obtain ⟨hid, hrank⟩ := tensorTopProjector_idempotent_rankOne hq p R hquad hbraid hclosed
    hne hnext hweight
  obtain ⟨u, v, hpair, hfactor⟩ := matrixRankOne_normalized_caps _ hid hrank
  have hshift : Hecke.antisymmetrizer (s.shift 1).T (q ^ 2) (p + 1) =
      Trace.insertTop u * Trace.removeTop v := by
    rw [show Hecke.antisymmetrizer (s.shift 1).T (q ^ 2) (p + 1) =
      liftLast (I := I) (tensorTopProjector R q p) from newtonTensorSystem_shift q hq R p hquad hbraid,
      ← hfactor, liftLast_eq_cap_product]
  have hcompress := firstCompression_of_vanishing hq p s R u v
    (newtonTensorSystem_first q hq R p hquad hbraid) hshift
    (newtonTensorSystem_next q hq R p hquad hbraid hnext) hweight
  have hn := hweight (p + 1) (by omega) (by omega)
  have hW := Trace.weightOfInverse_eq_inv_smul_topWeight R inv hInv u v _
    (div_ne_zero hq hn) hpair hcompress
  have hscalar : (q / newtonWeight q (p + 1))⁻¹ = qInteger q (p + 1) / q ^ (p + 1) := by
    rw [inv_div, qInteger, Nat.add_sub_cancel, pow_succ]
    exact (mul_div_mul_left _ _ (pow_ne_zero p hq)).symm
  have htrace : Matrix.trace (Trace.weightOfInverse inv) = qInteger q (p + 1) / q ^ (p + 1) := by
    rw [hW, hscalar, Matrix.trace_smul, Trace.trace_topWeight u v hpair, smul_eq_mul, mul_one]
  exact ⟨by rw [hW, hscalar, ← hfactor, leftProjectorWeight_cap], htrace,
    (Trace.trace_rightWeightOfInverse_eq_trace_weightOfInverse inv).trans htrace⟩

end QuantumCharacteristicIdentities
