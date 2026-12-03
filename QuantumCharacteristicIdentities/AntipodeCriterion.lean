module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Checking an antipode on algebra generators -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators Coalgebra
open Coalgebra Bialgebra WithConv

variable {K A : Type*} [CommRing K] [Ring A] [Bialgebra K A]

/-- The linear map underlying a scalar-preserving algebra antihomomorphism. -/
def antiLinear (σ : A →ₐ[K] Aᵐᵒᵖ) : A →ₗ[K] A :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp σ.toLinearMap

@[simp] theorem antiLinear_apply (σ : A →ₐ[K] Aᵐᵒᵖ) (x : A) :
    antiLinear σ x = (σ x).unop := rfl

@[simp] theorem antiLinear_one (σ : A →ₐ[K] Aᵐᵒᵖ) : antiLinear σ 1 = 1 := by
  rw [antiLinear_apply, map_one, MulOpposite.unop_one]

theorem antiLinear_mul (σ : A →ₐ[K] Aᵐᵒᵖ) (a b : A) :
    antiLinear σ (a * b) = antiLinear σ b * antiLinear σ a := by
  rw [antiLinear_apply, map_mul, MulOpposite.unop_mul, antiLinear_apply, antiLinear_apply]

/-- The elements satisfying both antipode identities for a candidate
antihomomorphism form a subalgebra. -/
def antipodeCompatible (σ : A →ₐ[K] Aᵐᵒᵖ) : Subalgebra K A where
  carrier := { x | (toConv (antiLinear σ) * toConv LinearMap.id : WithConv (A →ₗ[K] A)) x = algebraMap K A (counit x)
    ∧ (toConv LinearMap.id * toConv (antiLinear σ) : WithConv (A →ₗ[K] A)) x = algebraMap K A (counit x) }
  zero_mem' := by simp
  one_mem' := by
    let repr : Coalgebra.Repr K (1 : A) Unit := ⟨Finset.univ, fun _ => 1, fun _ => 1, by
      simp [Algebra.TensorProduct.one_def]⟩
    change (toConv (antiLinear σ) * toConv LinearMap.id : WithConv (A →ₗ[K] A)) (1 : A) = _ ∧
      (toConv LinearMap.id * toConv (antiLinear σ) : WithConv (A →ₗ[K] A)) (1 : A) = _
    rw [repr.convMul_apply, repr.convMul_apply]
    simp [repr]
  algebraMap_mem' r := by
    let repr : Coalgebra.Repr K (algebraMap K A r) Unit := ⟨Finset.univ, fun _ => algebraMap K A r,
      fun _ => 1, by simp [Algebra.TensorProduct.algebraMap_apply]⟩
    have h : antiLinear σ (algebraMap K A r) = algebraMap K A r := by
      rw [antiLinear_apply, AlgHom.commutes]
      rfl
    change (toConv (antiLinear σ) * toConv LinearMap.id : WithConv (A →ₗ[K] A)) (algebraMap K A r) = _ ∧
      (toConv LinearMap.id * toConv (antiLinear σ) : WithConv (A →ₗ[K] A)) (algebraMap K A r) = _
    rw [repr.convMul_apply, repr.convMul_apply]
    simp [repr, h]
  add_mem' {a b} ha hb := by
    let left := (toConv (antiLinear σ) * toConv LinearMap.id : WithConv (A →ₗ[K] A)).ofConv
    let right := (toConv LinearMap.id * toConv (antiLinear σ) : WithConv (A →ₗ[K] A)).ofConv
    change left a = _ ∧ right a = _ at ha
    change left b = _ ∧ right b = _ at hb
    change left (a + b) = _ ∧ right (a + b) = _
    simp only [map_add, ha.1, ha.2, hb.1, hb.2, and_self]
  mul_mem' {a b} ha hb := by
    let S := antiLinear σ
    let X := ℛ K a
    let Y := ℛ K b
    change (toConv S * toConv LinearMap.id : WithConv (A →ₗ[K] A)) a = _ ∧
      (toConv LinearMap.id * toConv S : WithConv (A →ₗ[K] A)) a = _ at ha
    change (toConv S * toConv LinearMap.id : WithConv (A →ₗ[K] A)) b = _ ∧
      (toConv LinearMap.id * toConv S : WithConv (A →ₗ[K] A)) b = _ at hb
    change (toConv S * toConv LinearMap.id : WithConv (A →ₗ[K] A)) (a * b) = _ ∧
      (toConv LinearMap.id * toConv S : WithConv (A →ₗ[K] A)) (a * b) = _
    have haL := ha.1
    have haR := ha.2
    have hbL := hb.1
    have hbR := hb.2
    rw [X.convMul_apply] at haL haR
    rw [Y.convMul_apply] at hbL hbR
    simp only [LinearMap.id_apply] at haL haR hbL hbR
    rw [(X.mul Y).convMul_apply, (X.mul Y).convMul_apply]
    constructor
    · change (∑ k ∈ X.index ×ˢ Y.index, S (X.left k.1 * Y.left k.2) * (X.right k.1 * Y.right k.2)) = _
      rw [Finset.sum_product, Finset.sum_comm]
      simp only [S, antiLinear_mul]
      change ∑ j ∈ Y.index, ∑ i ∈ X.index,
        (S (Y.left j) * S (X.left i)) * (X.right i * Y.right j) = _
      calc
        _ = ∑ j ∈ Y.index, S (Y.left j) * (∑ i ∈ X.index, S (X.left i) * X.right i) * Y.right j := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = ∑ j ∈ Y.index, algebraMap K A (counit a) * (S (Y.left j) * Y.right j) := by
          rw [haL]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Algebra.commutes, mul_assoc]
        _ = _ := by rw [← Finset.mul_sum, hbL, counit_mul, map_mul]
    · change (∑ k ∈ X.index ×ˢ Y.index, (X.left k.1 * Y.left k.2) * S (X.right k.1 * Y.right k.2)) = _
      rw [Finset.sum_product]
      simp only [S, antiLinear_mul]
      change ∑ i ∈ X.index, ∑ j ∈ Y.index,
        (X.left i * Y.left j) * (S (Y.right j) * S (X.right i)) = _
      calc
        _ = ∑ i ∈ X.index, X.left i * (∑ j ∈ Y.index, Y.left j * S (Y.right j)) * S (X.right i) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = ∑ i ∈ X.index, (X.left i * S (X.right i)) * algebraMap K A (counit b) := by
          rw [hbR]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, Algebra.commutes, ← mul_assoc]
        _ = _ := by rw [← Finset.sum_mul, haR, counit_mul, map_mul]

/-- An antihomomorphism satisfying the two antipode identities on an algebra
generating set supplies a Hopf algebra structure. -/
abbrev hopfAlgebraOfAntipodeGenerators (σ : A →ₐ[K] Aᵐᵒᵖ) (s : Set A)
    (hgen : Algebra.adjoin K s = ⊤) (hs : s ⊆ antipodeCompatible σ) : HopfAlgebra K A := by
  have h : ∀ x, x ∈ antipodeCompatible σ := by
    have he := Algebra.adjoin_le (R := K) hs
    rw [hgen] at he
    exact fun _ => he (by simp)
  apply HopfAlgebra.ofConvInverse (antiLinear σ)
  · ext x
    exact (h x).1
  · ext x
    exact (h x).2

end QuantumCharacteristicIdentities
