module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic

/-! # Directional derivatives of polynomial functions of matrix entries -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix MvPolynomial

variable {I K A : Type*} [Fintype I] [CommRing K] [CommRing A] [Algebra K A]

/-- The directional derivative of a matrix polynomial at a point. -/
noncomputable def matrixDirectionalDerivative (p : MvPolynomial (I × I) K) (L : Matrix I I A) :
    Matrix I I A →ₗ[A] A where
  toFun V := ∑ a : I × I, V a.1 a.2 * MvPolynomial.aeval (fun b : I × I => L b.1 b.2) (pderiv a p)
  map_add' V W := by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c V := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp] theorem matrixDirectionalDerivative_apply (p : MvPolynomial (I × I) K) (L V : Matrix I I A) :
    matrixDirectionalDerivative p L V =
      ∑ a : I × I, V a.1 a.2 * MvPolynomial.aeval (fun b : I × I => L b.1 b.2) (pderiv a p) :=
  rfl

end QuantumCharacteristicIdentities
