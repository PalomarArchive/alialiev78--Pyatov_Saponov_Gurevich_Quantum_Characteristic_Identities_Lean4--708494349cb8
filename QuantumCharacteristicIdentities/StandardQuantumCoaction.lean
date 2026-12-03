module

public import QuantumCharacteristicIdentities.QuantumGroup
public import QuantumCharacteristicIdentities.AdjointCoaction
public import QuantumCharacteristicIdentities.StandardQuantumGroupWeight

/-! # The adjoint coaction of the standard inverse-adjoined RTT Hopf algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators TensorProduct
open Algebra.TensorProduct

variable {K : Type*} [Field K]

/-- The inverse-adjoined standard RTT algebra with its Hopf structure. -/
@[instance_reducible] noncomputable def standardRTTHopfAlgebra (q : K) (hq : q ≠ 0) (N : ℕ) :
    HopfAlgebra K (RTT.Invertible.Algebra (standardR (ι := Fin N) q)) :=
  RTT.Invertible.hopfAlgebra (standardR q) (standardClosedInverse q N) ((q ^ (2 * N))⁻¹)
    (inv_ne_zero (pow_ne_zero _ hq)) (standardClosedInverse_mul q hq N)
    (mul_standardClosedInverse q hq N)
    (standard_weight_product q hq _ (standardClosedInverse_mul q hq N))

/-- The standard left adjoint coaction in (2.6), with its canonical RTT matrix. -/
noncomputable def standardAdjointCoaction (q : K) (hq : q ≠ 0) (N : ℕ) :
    Reflection.Algebra (standardR (ι := Fin N) q) →ₐ[K]
      RTT.Invertible.Algebra (standardR (ι := Fin N) q) ⊗[K]
        Reflection.Algebra (standardR (ι := Fin N) q) :=
  letI := standardRTTHopfAlgebra q hq N
  Adjoint.hopfLeftCoaction (standardR q) (RTT.Invertible.generators (standardR q))
    (RTT.Invertible.generators_satisfy _) (RTT.Invertible.generators_multiplicative _)

/-- The standard generator images are the tensor products in (2.6), with
the actual inverses adjoined to the universal RTT matrix. -/
theorem standardAdjointCoaction_generator (q : K) (hq : q ≠ 0) (N : ℕ) (i j : Fin N) :
    let R := standardR (ι := Fin N) q
    let T := RTT.Invertible.generators R
    let S := RTT.Invertible.inverses R
    standardAdjointCoaction q hq N (Reflection.generators R i j) =
      ∑ a, ∑ b, (T i a * S b j) ⊗ₜ[K] Reflection.generators R a b := by
  let _ := standardRTTHopfAlgebra q hq N
  let R := standardR (ι := Fin N) q
  let T := RTT.Invertible.generators R
  let hT := RTT.Invertible.generators_multiplicative R
  have hS : RTT.antipodeMatrix (K := K) T = RTT.Invertible.inverses R :=
    left_inv_eq_right_inv (RTT.antipodeMatrix_mul T hT) (RTT.Invertible.generators_mul_inverses R)
  have h := Adjoint.hopfLeftCoaction_generator R T (RTT.Invertible.generators_satisfy R) hT i j
  rw [hS] at h
  exact h

set_option maxHeartbeats 800000 in
/-- The standard left adjoint coaction satisfies coassociativity. -/
theorem standardAdjointCoaction_coassoc (q : K) (hq : q ≠ 0) (N : ℕ) :
    let R := standardR (ι := Fin N) q
    let H := RTT.Invertible.Algebra R
    let A := Reflection.Algebra R
    let δ := standardAdjointCoaction q hq N
    (Algebra.TensorProduct.assoc K K K H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom K H) (.id K A)).comp δ) =
      (Algebra.TensorProduct.map (.id K H) δ).comp δ := by
  let R := standardR (ι := Fin N) q
  let H := RTT.Invertible.Algebra R
  let _ : HopfAlgebra K H := standardRTTHopfAlgebra q hq N
  exact Adjoint.hopfLeftCoaction_coassoc (H := H) R (RTT.Invertible.generators R)
    (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)

set_option maxHeartbeats 800000 in
/-- The standard left adjoint coaction satisfies the counit identity. -/
theorem standardAdjointCoaction_counit (q : K) (hq : q ≠ 0) (N : ℕ) :
    let R := standardR (ι := Fin N) q
    let H := RTT.Invertible.Algebra R
    let A := Reflection.Algebra R
    let δ := standardAdjointCoaction q hq N
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K H) (.id K A)).comp δ =
      (Algebra.TensorProduct.lid K A).symm.toAlgHom := by
  let R := standardR (ι := Fin N) q
  let H := RTT.Invertible.Algebra R
  let _ : HopfAlgebra K H := standardRTTHopfAlgebra q hq N
  exact Adjoint.hopfLeftCoaction_counit (H := H) R (RTT.Invertible.generators R)
    (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)

set_option maxHeartbeats 800000 in
/-- The trace powers (2.12) are coinvariant for the canonical standard coaction. -/
theorem standardAdjointCoaction_trace_power (q : K) (hq : q ≠ 0) (N n : ℕ) :
    let R := standardR (ι := Fin N) q
    let L := Reflection.generators R
    standardAdjointCoaction q hq N (standardTrace1997 q (L ^ n)) =
      includeRight (standardTrace1997 q (L ^ n)) := by
  let R := standardR (ι := Fin N) q
  let H := RTT.Invertible.Algebra R
  let _ : HopfAlgebra K H := standardRTTHopfAlgebra q hq N
  exact Adjoint.hopfLeftCoaction_weighted_power_closed (H := H) R (standardClosedInverse q N)
    (RTT.Invertible.generators R) (RTT.Invertible.generators_satisfy R) (RTT.Invertible.generators_multiplicative R)
    (standardClosedInverse_mul q hq N) (mul_standardClosedInverse q hq N) n

/-- The closed trace and the explicit 1995 normalization give the same
coinvariant power sums. -/
theorem standardAdjointCoaction_powerSum1995 (q : K) (hq : q ≠ 0) (N n : ℕ) :
    let R := standardR (ι := Fin N) q
    let L := Reflection.generators R
    standardAdjointCoaction q hq N (standardPowerSum1995 q L n) =
      includeRight (standardPowerSum1995 q L n) := by
  simp only [standardPowerSum1995, standardPowerSum1995_eq q hq, map_mul,
    AlgHom.commutes, standardAdjointCoaction_trace_power q hq N n]

/-- The actual standard contracted minors are coinvariant for the same
canonical coaction. -/
theorem standardAdjointCoaction_minor (q : K) (hq : q ≠ 0) (N : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hweight : ∀ j, 0 < j → j ≤ N + 1 → newtonWeight q j ≠ 0)
    {j : ℕ} (hj : j ≤ N + 1) :
    let R := standardR (ι := Fin (N + 1)) q
    let L := Reflection.generators R
    let minor := standardMinor1995 q N (standardMatrixWord q N L)
    standardAdjointCoaction q hq (N + 1) (minor j) = includeRight (minor j) := by
  let R := standardR (ι := Fin (N + 1)) q
  let H := RTT.Invertible.Algebra R
  let T := RTT.Invertible.generators R
  let _ := standardRTTHopfAlgebra q hq (N + 1)
  let hT := RTT.Invertible.generators_multiplicative R
  exact Adjoint.leftCoaction_standardMinor q hq N (HopfAlgebra.antipodeAlgHomOp K H) T
    (RTT.Invertible.generators_satisfy R) (RTT.mul_antipodeMatrix T hT) (RTT.antipodeMatrix_mul T hT)
    hdiag hweight hj

end QuantumCharacteristicIdentities
