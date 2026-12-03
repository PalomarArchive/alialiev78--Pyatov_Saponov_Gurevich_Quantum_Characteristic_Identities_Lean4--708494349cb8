module

public import QuantumCharacteristicIdentities.GenericAdjointCoaction
public import QuantumCharacteristicIdentities.GenericRightWeight

/-! # The two trace weights of a closed even Hecke symmetry -/

@[expose] public section

namespace QuantumCharacteristicIdentities.ClosedEvenHecke

open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {R inv : Matrix (I × I) (I × I) K} {q : K} {p : ℕ}

/-- The Newton weight hypothesis also supplies the projector normalizers. -/
theorem geometric_ne_zero (h : ClosedEvenHecke R inv q p) {k : ℕ} (hk : k < p + 2) :
    Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
  rw [show Hecke.geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k
    from (qInteger_succ_mul_pow q h.parameter_ne_zero k).symm, qInteger]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.parameter_ne_zero)
    (h.normalizers _ (by omega) (by omega))) (pow_ne_zero _ h.parameter_ne_zero)

/-- Both weights are normalized contractions of the same top projector. -/
theorem weight_formulas (h : ClosedEvenHecke R inv q p) :
    let γ := qInteger q (p + 1) / q ^ (p + 1)
    Trace.weightOfInverse inv = γ • leftProjectorWeight (tensorTopProjector R q p) ∧
      Trace.rightWeightOfInverse inv = γ • rightTensorWeight p (tensorProjector R q (p + 1)) :=
  ⟨(tensorTraceWeight_normalization h.parameter_ne_zero p R inv h.inverse_left h.hecke h.braid
    h.top_ne_zero h.next_eq_zero h.normalizers).1,
    rightWeightOfInverse_eq_rightTensorWeight R inv q h.parameter_ne_zero p h.hecke h.braid
      h.inverse_right (fun _ hk => h.geometric_ne_zero hk) h.top_ne_zero h.next_eq_zero⟩

/-- The top projector, the sign eigenrelations, and both weight formulas in
(2.21)–(2.23) hold for a single normalized Levi-Civita pair. -/
theorem leviCivita_weight_formulas (h : ClosedEvenHecke R inv q p) :
    let γ := qInteger q (p + 1) / q ^ (p + 1)
    let left := Fin.consEquiv (fun _ : Fin (p + 1) => I)
    ∃ u v : (Fin (p + 1) → I) → K, v ⬝ᵥ u = 1 ∧
      tensorProjector R q (p + 1) = vecMulVec u v ∧
      (∀ i, i + 1 < p + 1 → tensorAdjacent R (p + 1) i *ᵥ u = (-q⁻¹) • u) ∧
      (∀ i, i + 1 < p + 1 → v ᵥ* tensorAdjacent R (p + 1) i = (-q⁻¹) • v) ∧
      Trace.weightOfInverse inv = γ • Trace.topWeight (u ∘ left) (v ∘ left) ∧
      Trace.rightWeightOfInverse inv =
        γ • Trace.rightTopWeight (u ∘ rightTopEquiv p) (v ∘ rightTopEquiv p) := by
  have hclosed : IsUnit (Trace.firstTransposeUnbraided R) :=
    isUnit_iff_exists_inv'.mpr ⟨inv, h.inverse_left⟩
  obtain ⟨u, v, hpair, hfactor, hu, hv⟩ := tensorProjector_top_tensors R q h.parameter_ne_zero
    h.hecke h.braid hclosed (p + 1) (by omega) (fun _ hk => h.geometric_ne_zero hk)
    h.top_ne_zero h.next_eq_zero
  obtain ⟨hC, hB⟩ := h.weight_formulas
  refine ⟨u, v, hpair, hfactor, hu, hv, ?_, ?_⟩
  · rw [hC]
    congr 1
    let e := Fin.consEquiv (fun _ : Fin (p + 1) => I)
    change leftProjectorWeight (Matrix.reindex e.symm e.symm (tensorProjector R q (p + 1))) = _
    rw [hfactor]
    rfl
  · rw [hB, hfactor, rightTensorWeight_factorization]

/-- The ordinary trace of B in (2.24) is the rank normalization. -/
theorem rightWeight_trace (h : ClosedEvenHecke R inv q p) :
    Matrix.trace (Trace.rightWeightOfInverse inv) = qInteger q (p + 1) / q ^ (p + 1) :=
  (tensorTraceWeight_normalization h.parameter_ne_zero p R inv h.inverse_left h.hecke h.braid
    h.top_ne_zero h.next_eq_zero h.normalizers).2.2

end QuantumCharacteristicIdentities.ClosedEvenHecke
