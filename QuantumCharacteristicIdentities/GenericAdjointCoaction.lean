module

public import QuantumCharacteristicIdentities.GenericTraceWeight
public import QuantumCharacteristicIdentities.QuantumGroup
public import QuantumCharacteristicIdentities.AdjointCoaction

/-! # The adjoint coaction for an arbitrary closed even Hecke symmetry -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators TensorProduct

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Elementary data of a closed Hecke braiding of even rank `p + 1`.
The inverse of the unbraided partial transpose is supplied by its equations. -/
structure ClosedEvenHecke (R inv : Matrix (I × I) (I × I) K) (q : K) (p : ℕ) : Prop where
  parameter_ne_zero : q ≠ 0
  hecke : R * R = 1 + (q - q⁻¹) • R
  braid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
    Trace.lastPair R * Trace.firstPair R * Trace.lastPair R
  inverse_left : inv * Trace.firstTransposeUnbraided R = 1
  inverse_right : Trace.firstTransposeUnbraided R * inv = 1
  top_ne_zero : tensorProjector R q (p + 1) ≠ 0
  next_eq_zero : tensorProjector R q (p + 2) = 0
  normalizers : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0

namespace ClosedEvenHecke

variable {R inv : Matrix (I × I) (I × I) K} {q : K} {p : ℕ}

/-- The rank determines the trace of the closedness weight. -/
theorem weight_trace (h : ClosedEvenHecke R inv q p) :
    Matrix.trace (Trace.weightOfInverse inv) = qInteger q (p + 1) / q ^ (p + 1) :=
  (tensorTraceWeight_normalization h.parameter_ne_zero p R inv h.inverse_left h.hecke h.braid
    h.top_ne_zero h.next_eq_zero h.normalizers).2.1

/-- The inverse-adjoined RTT algebra of the closed even Hecke symmetry. -/
@[instance_reducible] noncomputable def hopfAlgebra (h : ClosedEvenHecke R inv q p) :
    HopfAlgebra K (RTT.Invertible.Algebra R) :=
  RTT.Invertible.hopfAlgebra_of_evenTrace q h.parameter_ne_zero (p + 1) (Nat.succ_pos p)
    R inv h.hecke h.inverse_left h.inverse_right h.braid h.weight_trace

/-- The adjoint left coaction on the universal reflection-equation algebra. -/
noncomputable def adjointCoaction (h : ClosedEvenHecke R inv q p) :
    Reflection.Algebra R →ₐ[K] RTT.Invertible.Algebra R ⊗[K] Reflection.Algebra R :=
  letI := h.hopfAlgebra
  Adjoint.hopfLeftCoaction R (RTT.Invertible.generators R)
    (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)

theorem adjointCoaction_generator (h : ClosedEvenHecke R inv q p) (i j : I) :
    h.adjointCoaction (Reflection.generators R i j) =
      ∑ a, ∑ b, (RTT.Invertible.generators R i a * RTT.Invertible.inverses R b j) ⊗ₜ[K]
        Reflection.generators R a b := by
  let _ := h.hopfAlgebra
  let T := RTT.Invertible.generators R
  let hT := RTT.Invertible.generators_multiplicative R
  have hS : RTT.antipodeMatrix (K := K) T = RTT.Invertible.inverses R :=
    left_inv_eq_right_inv (RTT.antipodeMatrix_mul T hT) (RTT.Invertible.generators_mul_inverses R)
  have he := Adjoint.hopfLeftCoaction_generator R T (RTT.Invertible.generators_satisfy R) hT i j
  rw [hS] at he
  exact he

set_option maxHeartbeats 800000 in
/-- Coassociativity of the adjoint coaction. -/
theorem adjointCoaction_coassoc (h : ClosedEvenHecke R inv q p) :
    let H := RTT.Invertible.Algebra R
    let A := Reflection.Algebra R
    let δ := h.adjointCoaction
    (Algebra.TensorProduct.assoc K K K H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom K H) (.id K A)).comp δ) =
      (Algebra.TensorProduct.map (.id K H) δ).comp δ := by
  let H := RTT.Invertible.Algebra R
  let _ : HopfAlgebra K H := h.hopfAlgebra
  exact Adjoint.hopfLeftCoaction_coassoc (H := H) R (RTT.Invertible.generators R)
    (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)

set_option maxHeartbeats 800000 in
/-- Counitality of the adjoint coaction. -/
theorem adjointCoaction_counit (h : ClosedEvenHecke R inv q p) :
    let H := RTT.Invertible.Algebra R
    let A := Reflection.Algebra R
    let δ := h.adjointCoaction
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K H) (.id K A)).comp δ =
      (Algebra.TensorProduct.lid K A).symm.toAlgHom := by
  let H := RTT.Invertible.Algebra R
  let _ : HopfAlgebra K H := h.hopfAlgebra
  exact Adjoint.hopfLeftCoaction_counit (H := H) R (RTT.Invertible.generators R)
    (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)

set_option maxHeartbeats 800000 in
/-- Quantum traces of all powers are coinvariant under the adjoint coaction. -/
theorem adjointCoaction_trace_power (h : ClosedEvenHecke R inv q p) (n : ℕ) :
    let x := Trace.weighted (Trace.weightOfInverse inv) (Reflection.generators R ^ n)
    h.adjointCoaction x = Algebra.TensorProduct.includeRight x := by
  let H := RTT.Invertible.Algebra R
  let _ : HopfAlgebra K H := h.hopfAlgebra
  exact Adjoint.hopfLeftCoaction_weighted_power_closed (H := H) R inv (RTT.Invertible.generators R)
    (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)
    h.inverse_left h.inverse_right n

/-- The power sums of the 1997 normalization are central. -/
theorem powerSum_central (h : ClosedEvenHecke R inv q p) (n : ℕ) :
    q • Trace.weighted (Trace.weightOfInverse inv) (Reflection.generators R ^ n) ∈
      Subalgebra.center K (Reflection.Algebra R) :=
  (Subalgebra.center K (Reflection.Algebra R)).smul_mem
    (Trace.weighted_power_central_of_hecke R inv (q - q⁻¹) h.hecke h.inverse_left h.inverse_right
      h.braid n) q

end ClosedEvenHecke

end QuantumCharacteristicIdentities
