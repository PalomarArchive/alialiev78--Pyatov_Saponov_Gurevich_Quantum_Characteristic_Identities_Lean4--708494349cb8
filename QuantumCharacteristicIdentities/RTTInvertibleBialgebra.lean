module

public import QuantumCharacteristicIdentities.RTTInvertible
public import Mathlib.RingTheory.Bialgebra.Hom

/-! # The bialgebra of the inverse-adjoined RTT matrix

The coproduct is matrix multiplication on the generator matrix. The
inverse matrix therefore has the tensor factors in the reverse order.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT.Invertible

open scoped BigOperators TensorProduct
open _root_.Algebra.TensorProduct

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

section TensorPair

variable {A B : Type*} [Ring A] [Ring B] [_root_.Algebra K A] [_root_.Algebra K B]

private theorem map_inverse (f : A →ₐ[K] B) (T S : Matrix I I A) (h : T * S = 1) :
    T.map f * S.map f = 1 := by
  rw [← Matrix.map_mul (f := f), h]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem tensorPair_mul_inv (T S : Matrix I I A) (hTS : T * S = 1) :
    let f : A →ₐ[K] A ⊗[K] A := includeLeft
    let g : A →ₐ[K] A ⊗[K] A := includeRight
    (T.map f * T.map g) * (S.map g * S.map f) = 1 := by
  let f : A →ₐ[K] A ⊗[K] A := includeLeft
  let g : A →ₐ[K] A ⊗[K] A := includeRight
  change (T.map f * T.map g) * (S.map g * S.map f) = 1
  rw [mul_assoc (T.map f), ← mul_assoc (T.map g), map_inverse g T S hTS,
    one_mul, map_inverse f T S hTS]

private theorem tensorPair_inv_mul (T S : Matrix I I A) (hST : S * T = 1) :
    let f : A →ₐ[K] A ⊗[K] A := includeLeft
    let g : A →ₐ[K] A ⊗[K] A := includeRight
    (S.map g * S.map f) * (T.map f * T.map g) = 1 := by
  let f : A →ₐ[K] A ⊗[K] A := includeLeft
  let g : A →ₐ[K] A ⊗[K] A := includeRight
  change (S.map g * S.map f) * (T.map f * T.map g) = 1
  rw [mul_assoc (S.map g), ← mul_assoc (S.map f), map_inverse f S T hST,
    one_mul, map_inverse g S T hST]

private theorem tensorPair_satisfies (R : Matrix (I × I) (I × I) K) (T : Matrix I I A)
    (hRTT : RTT.Satisfies R T) :
    let f : A →ₐ[K] A ⊗[K] A := includeLeft
    let g : A →ₐ[K] A ⊗[K] A := includeRight
    RTT.Satisfies R (T.map f * T.map g) := by
  let f : A →ₐ[K] A ⊗[K] A := includeLeft
  let g : A →ₐ[K] A ⊗[K] A := includeRight
  exact (hRTT.map f).mul_of_commute (hRTT.map g)
    fun i j k l => (Commute.one_right (T i j)).tmul (Commute.one_left (T k l))

end TensorPair

/-- The coproduct multiplies the two copies of the RTT matrix and takes its
inverse in the reverse order. -/
def coproduct (R : Matrix (I × I) (I × I) K) : Algebra R →ₐ[K] Algebra R ⊗[K] Algebra R :=
  letI : Ring (Algebra R) := inferInstance
  letI : _root_.Algebra K (Algebra R) := inferInstance
  let f : Algebra R →ₐ[K] Algebra R ⊗[K] Algebra R := includeLeft
  let g : Algebra R →ₐ[K] Algebra R ⊗[K] Algebra R := includeRight
  let T := generators R
  let S := inverses R
  lift R (T.map f * T.map g) (S.map g * S.map f)
    (by exact tensorPair_satisfies R T (generators_satisfy R))
    (by exact tensorPair_mul_inv T S (generators_mul_inverses R))
    (by exact tensorPair_inv_mul T S (inverses_mul_generators R))

@[simp] theorem coproduct_generators (R : Matrix (I × I) (I × I) K) (i j : I) :
    coproduct R (generators R i j) = ∑ k, generators R i k ⊗ₜ[K] generators R k j := by
  rw [coproduct, lift_generators, Matrix.mul_apply]
  simp [tmul_mul_tmul]

@[simp] theorem coproduct_inverses (R : Matrix (I × I) (I × I) K) (i j : I) :
    coproduct R (inverses R i j) = ∑ k, inverses R k j ⊗ₜ[K] inverses R i k := by
  rw [coproduct, lift_inverses, Matrix.mul_apply]
  simp [tmul_mul_tmul]

/-- The counit sends the RTT matrix and its inverse to the identity. -/
def counit (R : Matrix (I × I) (I × I) K) : Algebra R →ₐ[K] K :=
  lift R 1 1 (RTT.one_satisfies R) (one_mul 1) (one_mul 1)

@[simp] theorem counit_generators (R : Matrix (I × I) (I × I) K) (i j : I) :
    counit R (generators R i j) = (1 : Matrix I I K) i j :=
  lift_generators R _ _ _ _ _ i j

@[simp] theorem counit_inverses (R : Matrix (I × I) (I × I) K) (i j : I) :
    counit R (inverses R i j) = (1 : Matrix I I K) i j :=
  lift_inverses R _ _ _ _ _ i j

/-- The inverse-adjoined RTT quotient is a bialgebra. -/
instance (R : Matrix (I × I) (I × I) K) : Bialgebra K (Algebra R) :=
  letI : Ring (Algebra R) := inferInstance
  letI : _root_.Algebra K (Algebra R) := inferInstance
  Bialgebra.ofAlgHom (coproduct R) (counit R)
    (by
      apply hom_ext (A := Algebra R ⊗[K] (Algebra R ⊗[K] Algebra R)) R
      · intro i j
        simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
        exact Finset.sum_comm
      · intro i j
        simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
        exact Finset.sum_comm)
    (by
      apply hom_ext (A := K ⊗[K] Algebra R) R
      · intro i j
        simp only [AlgHom.comp_apply, coproduct_generators, map_sum, map_tmul,
          counit_generators, AlgHom.id_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp
      · intro i j
        simp only [AlgHom.comp_apply, coproduct_inverses, map_sum, map_tmul,
          counit_inverses, AlgHom.id_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [hk]
        · simp)
    (by
      apply hom_ext (A := Algebra R ⊗[K] K) R
      · intro i j
        simp only [AlgHom.comp_apply, coproduct_generators, map_sum, map_tmul,
          counit_generators, AlgHom.id_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      · intro i j
        simp only [AlgHom.comp_apply, coproduct_inverses, map_sum, map_tmul,
          counit_inverses, AlgHom.id_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp)

/-- The canonical map from the RTT bialgebra to the bialgebra with an
adjoined inverse sends each matrix generator to its counterpart. -/
def ofRTT (R : Matrix (I × I) (I × I) K) : RTT.Algebra R →ₐc[K] Algebra R := by
  let f := RTT.lift R (generators R) (generators_satisfy R)
  refine BialgHom.ofAlgHom f ?_ ?_
  · apply RTT.hom_ext R
    intro i j
    change counit R (f (RTT.generators R i j)) = RTT.counit R (RTT.generators R i j)
    simp only [f, RTT.lift_generators, counit_generators, RTT.counit_generators]
  · apply RTT.hom_ext R
    intro i j
    change map f f (RTT.coproduct R (RTT.generators R i j)) = coproduct R (f (RTT.generators R i j))
    simp only [RTT.coproduct_generators, map_sum, map_tmul, f, RTT.lift_generators, coproduct_generators]

@[simp] theorem ofRTT_generators (R : Matrix (I × I) (I × I) K) (i j : I) :
    ofRTT R (RTT.generators R i j) = generators R i j :=
  RTT.lift_generators R (generators R) (generators_satisfy R) i j

end QuantumCharacteristicIdentities.RTT.Invertible
