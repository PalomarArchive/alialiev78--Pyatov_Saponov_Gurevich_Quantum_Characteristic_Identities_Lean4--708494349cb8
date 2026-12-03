module

public import QuantumCharacteristicIdentities.RTTHopf
public import QuantumCharacteristicIdentities.AdjointInvariant

/-! # The left and right coactions on the reflection equation algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Adjoint

open scoped BigOperators TensorProduct
open Algebra.TensorProduct

variable {K I H : Type*} [CommRing K] [Fintype I] [DecidableEq I] [Ring H] [HopfAlgebra K H]

/-- The adjoint coaction (2.6) for an RTT multiplicative matrix in a Hopf
algebra, with the entrywise antipode as the inverse generator matrix. -/
def hopfLeftCoaction (R : Matrix (I × I) (I × I) K)
    (T : Matrix I I H) (hRTT : RTT.Satisfies R T) (hT : RTT.Multiplicative (K := K) T) :
    Reflection.Algebra R →ₐ[K] H ⊗[K] Reflection.Algebra R :=
  leftCoaction R T (RTT.antipodeMatrix (K := K) T) hRTT
    (RTT.mul_antipodeMatrix T hT) (RTT.antipodeMatrix_mul T hT)

@[simp] theorem hopfLeftCoaction_generator (R : Matrix (I × I) (I × I) K)
    (T : Matrix I I H) (hRTT : RTT.Satisfies R T) (hT : RTT.Multiplicative (K := K) T)
    (i j : I) :
    hopfLeftCoaction R T hRTT hT (Reflection.generators R i j) =
      ∑ a, ∑ b, (T i a * RTT.antipodeMatrix (K := K) T b j) ⊗ₜ[K] Reflection.generators R a b := by
  exact leftCoaction_generator_tmul R T (RTT.antipodeMatrix T) hRTT
    (RTT.mul_antipodeMatrix T hT) (RTT.antipodeMatrix_mul T hT) i j

omit [DecidableEq I] in
private theorem sum_exchange_pairs {M : Type*} [AddCommMonoid M] (f : I → I → I → I → M) :
    (∑ k, ∑ l, ∑ a, ∑ b, f k l a b) = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b := by
  calc
    _ = ∑ k, ∑ a, ∑ l, ∑ b, f k l a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ l, ∑ b, f k l a b := Finset.sum_comm
    _ = ∑ a, ∑ k, ∑ b, ∑ l, f k l a b := Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 1000000 in
/-- The coassociativity axiom for the adjoint coaction. -/
theorem hopfLeftCoaction_coassoc (R : Matrix (I × I) (I × I) K)
    (T : Matrix I I H) (hRTT : RTT.Satisfies R T) (hT : RTT.Multiplicative (K := K) T) :
    let A := Reflection.Algebra R
    let δ := hopfLeftCoaction R T hRTT hT
    (Algebra.TensorProduct.assoc K K K H H A).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom K H) (.id K A)).comp δ) =
      (Algebra.TensorProduct.map (.id K H) δ).comp δ := by
  dsimp only
  apply Reflection.hom_ext R
  intro i j
  simp only [AlgHom.comp_apply, hopfLeftCoaction_generator, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply,
    Bialgebra.comul_mul, hT.comul, RTT.comul_antipodeMatrix T hT, Finset.sum_mul,
    Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
  let f (k l a b : I) := (T i a * RTT.antipodeMatrix (K := K) T b j) ⊗ₜ[K]
    ((T a k * RTT.antipodeMatrix (K := K) T l b) ⊗ₜ[K] Reflection.generators R k l)
  change (∑ k, ∑ l, ∑ b, ∑ a, f k l a b) = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b
  calc
    _ = ∑ k, ∑ l, ∑ a, ∑ b, f k l a b := Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := sum_exchange_pairs f

/-- The counit axiom for the adjoint coaction. -/
theorem hopfLeftCoaction_counit (R : Matrix (I × I) (I × I) K)
    (T : Matrix I I H) (hRTT : RTT.Satisfies R T) (hT : RTT.Multiplicative (K := K) T) :
    let A := Reflection.Algebra R
    let δ := hopfLeftCoaction R T hRTT hT
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom K H) (.id K A)).comp δ =
      (Algebra.TensorProduct.lid K A).symm.toAlgHom := by
  dsimp only
  apply Reflection.hom_ext R
  intro i j
  simp only [AlgHom.comp_apply, hopfLeftCoaction_generator, map_sum, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Bialgebra.counitAlgHom_apply, Bialgebra.counit_mul, hT.counit,
    RTT.counit_antipodeMatrix T hT, Matrix.one_apply, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.lid_symm_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The closedness weight gives coinvariant traces of all matrix powers
for the actual left Hopf coaction. -/
theorem hopfLeftCoaction_weighted_power_closed (R inv : Matrix (I × I) (I × I) K)
    (T : Matrix I I H) (hRTT : RTT.Satisfies R T) (hT : RTT.Multiplicative (K := K) T)
    (hleft : inv * Trace.firstTransposeUnbraided R = 1)
    (hright : Trace.firstTransposeUnbraided R * inv = 1) (n : ℕ) :
    let C := Trace.weightOfInverse inv
    hopfLeftCoaction R T hRTT hT (Trace.weighted C (Reflection.generators R ^ n)) =
      includeRight (Trace.weighted C (Reflection.generators R ^ n)) :=
  leftCoaction_weighted_power_closed R inv (HopfAlgebra.antipodeAlgHomOp K H) T hRTT
    (RTT.mul_antipodeMatrix T hT) (RTT.antipodeMatrix_mul T hT) hleft hright n

/-- The trivial right coaction in the second formula of (2.6). -/
def trivialRightCoaction (R : Matrix (I × I) (I × I) K) :
    Reflection.Algebra R →ₐ[K] Reflection.Algebra R ⊗[K] H :=
  Algebra.TensorProduct.includeLeft

@[simp] theorem trivialRightCoaction_apply (R : Matrix (I × I) (I × I) K) (x : Reflection.Algebra R) :
    trivialRightCoaction (H := H) R x = x ⊗ₜ[K] (1 : H) := rfl

/-- Coassociativity of the trivial right coaction. -/
theorem trivialRightCoaction_coassoc (R : Matrix (I × I) (I × I) K) :
    let A := Reflection.Algebra R
    let δ := trivialRightCoaction (H := H) R
    (Algebra.TensorProduct.assoc K K K A H H).toAlgHom.comp
      ((Algebra.TensorProduct.map δ (.id K H)).comp δ) =
      (Algebra.TensorProduct.map (.id K A) (Bialgebra.comulAlgHom K H)).comp δ := by
  dsimp only
  apply AlgHom.ext
  intro a
  simp [Algebra.TensorProduct.one_def]

/-- Counit for the trivial right coaction. -/
theorem trivialRightCoaction_counit (R : Matrix (I × I) (I × I) K) :
    let A := Reflection.Algebra R
    let δ := trivialRightCoaction (H := H) R
    (Algebra.TensorProduct.map (.id K A) (Bialgebra.counitAlgHom K H)).comp δ =
      (Algebra.TensorProduct.rid K K A).symm.toAlgHom := by
  dsimp only
  apply AlgHom.ext
  intro a
  simp

end QuantumCharacteristicIdentities.Adjoint
