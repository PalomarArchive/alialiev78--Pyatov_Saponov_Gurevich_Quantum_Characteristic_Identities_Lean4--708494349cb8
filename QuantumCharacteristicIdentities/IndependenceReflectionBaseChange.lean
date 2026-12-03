module

public import QuantumCharacteristicIdentities.Reflection
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Base change of universal reflection equation algebras -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Reflection

open scoped TensorProduct

noncomputable section

variable {C S I : Type*} [CommRing C] [CommRing S] [_root_.Algebra C S]
  [Fintype I] [DecidableEq I]

theorem satisfies_map_scalars_iff {B : Type*} [Ring B] [_root_.Algebra C B]
    [_root_.Algebra S B] [IsScalarTower C S B]
    (R : Matrix (I × I) (I × I) C) (L : Matrix I I B) :
    Satisfies (R.map (algebraMap C S)) L ↔ Satisfies R L := by
  have hscalar : scalarMatrix (A := B) (R.map (algebraMap C S)) = scalarMatrix (A := B) R := by
    ext x y
    exact (IsScalarTower.algebraMap_apply C S B (R x y)).symm
  unfold Satisfies relationLeft relationRight
  rw [hscalar]

theorem compHom_scalarTower (B : Type*) [Ring B] [_root_.Algebra S B] :
    letI : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
    IsScalarTower C S B := by
  let : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
  exact IsScalarTower.of_algebraMap_eq' (R := C) (S := S) (A := B) rfl

/-- Scalar extension preserves the defining reflection equation on the
universal generating matrix and induces a homomorphism of rings. -/
def baseChangeMap (R : Matrix (I × I) (I × I) C) :
    Algebra R →+* Algebra (R.map (algebraMap C S)) := by
  let B := Algebra (R.map (algebraMap C S))
  letI : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
  letI := compHom_scalarTower (C := C) (S := S) B
  exact (lift R (generators (R.map (algebraMap C S)))
    ((satisfies_map_scalars_iff R _).mp (generators_satisfy _))).toRingHom

@[simp]
theorem baseChangeMap_generators (R : Matrix (I × I) (I × I) C) (i j : I) :
    baseChangeMap (S := S) R (generators R i j) =
      generators (R.map (algebraMap C S)) i j := by
  let B := Algebra (R.map (algebraMap C S))
  let : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
  simp [baseChangeMap]

@[simp]
theorem baseChangeMap_scalar (R : Matrix (I × I) (I × I) C) (c : C) :
    baseChangeMap (S := S) R (algebraMap C (Algebra R) c) =
      algebraMap S (Algebra (R.map (algebraMap C S))) (algebraMap C S c) := by
  let B := Algebra (R.map (algebraMap C S))
  let : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
  simp [baseChangeMap, AlgHom.commutes]
  rfl

/-- A solution of a reflection equation extends to the tensor product along a
change of the scalar ring. -/
theorem satisfies_includeRight {A : Type*} [Ring A] [_root_.Algebra C A]
    (R : Matrix (I × I) (I × I) C) (L : Matrix I I A) (hL : Satisfies R L) :
    Satisfies (R.map (algebraMap C S))
      (L.map (_root_.Algebra.TensorProduct.includeRight : A →ₐ[C] S ⊗[C] A)) := by
  let incl : A →ₐ[C] S ⊗[C] A := _root_.Algebra.TensorProduct.includeRight
  let : IsScalarTower C S (S ⊗[C] A) :=
    IsScalarTower.of_algebraMap_eq' (R := C) (S := S) (A := S ⊗[C] A) rfl
  exact (satisfies_map_scalars_iff (S := S) (B := S ⊗[C] A) R _
    ).mpr (Satisfies.map (K := C) (I := I) (A := A) (B := S ⊗[C] A) hL incl)

/-- The universal algebra of the scalar-extended braid is the tensor
product of the original universal algebra with the larger scalar ring. -/
def baseChangeEquiv (R : Matrix (I × I) (I × I) C) :
    S ⊗[C] Algebra R ≃ₐ[S] Algebra (R.map (algebraMap C S)) := by
  let A := Algebra R
  let B := Algebra (R.map (algebraMap C S))
  letI : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
  letI := compHom_scalarTower (C := C) (S := S) B
  let f₀ : A →ₐ[C] B := ⟨baseChangeMap (S := S) R, baseChangeMap_scalar R⟩
  let f := AlgHom.liftEquiv C S A B f₀
  let incl : A →ₐ[C] S ⊗[C] A := _root_.Algebra.TensorProduct.includeRight
  let L : Matrix I I (S ⊗[C] A) := (generators R).map incl
  have hL : Satisfies (R.map (algebraMap C S)) L :=
    satisfies_includeRight (S := S) (A := A) R (generators R) (generators_satisfy R)
  let g : B →ₐ[S] S ⊗[C] A := lift _ L hL
  have hf (x : A) : f (incl x) = baseChangeMap (S := S) R x := by
    change f ((1 : S) ⊗ₜ[C] x) = _
    dsimp only [f]
    rw [AlgHom.liftEquiv_tmul, one_smul]
    rfl
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply hom_ext _
    intro i j
    change f (g (generators (R.map (algebraMap C S)) i j)) = _
    rw [show g (generators (R.map (algebraMap C S)) i j) = L i j from lift_generators _ _ _ _ _]
    exact (hf (generators R i j)).trans (baseChangeMap_generators R i j)
  · apply _root_.Algebra.TensorProduct.ext_ring (R := C)
    change ((g.comp f).restrictScalars C).comp incl =
      ((AlgHom.id S (S ⊗[C] A)).restrictScalars C).comp incl
    apply hom_ext (A := S ⊗[C] A) R
    intro i j
    change g (f (incl (generators R i j))) = incl (generators R i j)
    rw [hf, baseChangeMap_generators]
    exact lift_generators _ _ _ _ _

@[simp]
theorem baseChangeEquiv_one_tmul (R : Matrix (I × I) (I × I) C) (x : Algebra R) :
    baseChangeEquiv R ((1 : S) ⊗ₜ[C] x) = baseChangeMap (S := S) R x := by
  let B := Algebra (R.map (algebraMap C S))
  let : _root_.Algebra C B := _root_.Algebra.compHom B (algebraMap C S)
  let := compHom_scalarTower (C := C) (S := S) B
  let f₀ : Algebra R →ₐ[C] B := ⟨baseChangeMap (S := S) R, baseChangeMap_scalar R⟩
  change AlgHom.liftEquiv C S (Algebra R) B f₀ ((1 : S) ⊗ₜ[C] x) = _
  rw [AlgHom.liftEquiv_tmul, one_smul]
  rfl

/-- Left regularity is preserved under base change along a flat extension
of the scalar ring. -/
theorem baseChangeMap_mul_injective [Module.Flat C S]
    (R : Matrix (I × I) (I × I) C) (a : Algebra R)
    (ha : Function.Injective (a * ·)) :
    Function.Injective (baseChangeMap (S := S) R a * ·) := by
  let A := Algebra R
  let B := S ⊗[C] A
  let a' : B := (1 : S) ⊗ₜ[C] a
  let M : A →ₗ[C] A := LinearMap.mulLeft C a
  have hM : Function.Injective (M.lTensor S) :=
    Module.Flat.lTensor_preserves_injective_linearMap M ha
  have he : M.lTensor S = LinearMap.mulLeft C a' := by
    ext s b
    simp [M, a', _root_.Algebra.TensorProduct.tmul_mul_tmul]
  rw [he] at hM
  let e := baseChangeEquiv (S := S) R
  intro x y hxy
  apply e.symm.injective
  apply hM
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply]
  apply e.injective
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  change baseChangeEquiv R ((1 : S) ⊗ₜ[C] a) * x = baseChangeEquiv R ((1 : S) ⊗ₜ[C] a) * y
  rw [baseChangeEquiv_one_tmul]
  exact hxy

end

end QuantumCharacteristicIdentities.Reflection
