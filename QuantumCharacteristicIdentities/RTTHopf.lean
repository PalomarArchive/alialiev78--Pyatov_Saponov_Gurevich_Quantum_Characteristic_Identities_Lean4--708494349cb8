module

public import QuantumCharacteristicIdentities.RTT
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # RTT matrices in Hopf algebras -/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT

open scoped BigOperators TensorProduct

variable {K I H : Type*} [CommRing K] [Fintype I] [DecidableEq I] [Ring H]

/-- The matrix entries form a multiplicative matrix for the coalgebra. -/
structure Multiplicative [Bialgebra K H] (T : Matrix I I H) : Prop where
  comul (i j : I) : Coalgebra.comul (R := K) (T i j) = ∑ k, T i k ⊗ₜ[K] T k j
  counit (i j : I) : Coalgebra.counit (R := K) (T i j) = (1 : Matrix I I K) i j

/-- The universal RTT generator matrix has the defining matrix coproduct. -/
theorem generators_multiplicative (R : Matrix (I × I) (I × I) K) :
    Multiplicative (K := K) (generators R) :=
  ⟨coproduct_generators R, counit_generators R⟩

/-- An RTT multiplicative matrix in a bialgebra defines a bialgebra morphism
from the universal RTT bialgebra. -/
def liftBialgHom [Bialgebra K H] (R : Matrix (I × I) (I × I) K) (T : Matrix I I H)
    (hT : Satisfies R T) (h : Multiplicative (K := K) T) : Algebra R →ₐc[K] H := by
  refine BialgHom.ofAlgHom (lift R T hT) ?_ ?_
  · apply hom_ext R
    intro i j
    simp only [AlgHom.comp_apply, lift_generators, Bialgebra.counitAlgHom_apply]
    exact (h.counit i j).trans (counit_generators R i j).symm
  · apply hom_ext R
    intro i j
    change Algebra.TensorProduct.map (lift R T hT) (lift R T hT) (coproduct R (generators R i j)) =
      Coalgebra.comul (R := K) (lift R T hT (generators R i j))
    simp [h.comul]

@[simp] theorem liftBialgHom_generators [Bialgebra K H] (R : Matrix (I × I) (I × I) K)
    (T : Matrix I I H) (hRTT : Satisfies R T) (hT : Multiplicative (K := K) T) (i j : I) :
    liftBialgHom R T hRTT hT (generators R i j) = T i j :=
  lift_generators R T hRTT i j

/-- The antipode applied to each entry of a multiplicative matrix. -/
def antipodeMatrix [HopfAlgebra K H] (T : Matrix I I H) : Matrix I I H :=
  T.map (HopfAlgebra.antipode K)

section Hopf

variable [HopfAlgebra K H]

theorem antipodeMatrix_mul (T : Matrix I I H) (h : Multiplicative (K := K) T) :
    antipodeMatrix (K := K) T * T = 1 := by
  ext i j
  have he := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := K) (T i j)
  rw [h.comul, h.counit] at he
  simpa [Matrix.mul_apply, antipodeMatrix, Matrix.one_apply] using he

theorem mul_antipodeMatrix (T : Matrix I I H) (h : Multiplicative (K := K) T) :
    T * antipodeMatrix (K := K) T = 1 := by
  ext i j
  have he := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := K) (T i j)
  rw [h.comul, h.counit] at he
  simpa [Matrix.mul_apply, antipodeMatrix, Matrix.one_apply] using he

/-- The inverse matrix has the transposed order in its coproduct. This
matrix-specific proof uses only uniqueness of the two-sided inverse. -/
theorem comul_antipodeMatrix (T : Matrix I I H) (h : Multiplicative (K := K) T) (i j : I) :
    Coalgebra.comul (R := K) (antipodeMatrix (K := K) T i j) =
      ∑ k, antipodeMatrix (K := K) T k j ⊗ₜ[K] antipodeMatrix (K := K) T i k := by
  let S := antipodeMatrix (K := K) T
  let L : H →ₐ[K] H ⊗[K] H := Algebra.TensorProduct.includeLeft
  let R : H →ₐ[K] H ⊗[K] H := Algebra.TensorProduct.includeRight
  let Δ := Bialgebra.comulAlgHom K H
  have hΔ : T.map Δ = T.map L * T.map R := by
    ext a b
    simpa [Δ, L, R, Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul] using h.comul a b
  have hL : T.map L * S.map L = 1 := by
    rw [← Matrix.map_mul, mul_antipodeMatrix T h, Matrix.map_one L (map_zero L) (map_one L)]
  have hR : T.map R * S.map R = 1 := by
    rw [← Matrix.map_mul, mul_antipodeMatrix T h, Matrix.map_one R (map_zero R) (map_one R)]
  have hD : S.map Δ * T.map Δ = 1 := by
    rw [← Matrix.map_mul, antipodeMatrix_mul T h, Matrix.map_one Δ (map_zero Δ) (map_one Δ)]
  have he : S.map Δ = S.map R * S.map L := by
    apply left_inv_eq_right_inv hD
    rw [hΔ, Matrix.mul_assoc, ← Matrix.mul_assoc (T.map R), hR, Matrix.one_mul, hL]
  have hij := congrArg (fun M : Matrix I I (H ⊗[K] H) => M i j) he
  simpa [S, Δ, R, L, Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul] using hij

@[simp] theorem counit_antipodeMatrix (T : Matrix I I H) (h : Multiplicative (K := K) T) (i j : I) :
    Coalgebra.counit (R := K) (antipodeMatrix (K := K) T i j) = (1 : Matrix I I K) i j := by
  rw [antipodeMatrix, Matrix.map_apply, HopfAlgebra.counit_antipode, h.counit]

end Hopf

end QuantumCharacteristicIdentities.RTT
