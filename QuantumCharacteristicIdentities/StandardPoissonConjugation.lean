module

public import QuantumCharacteristicIdentities.StandardPoissonDirection
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Integrating matrix conjugation derivatives

In characteristic zero, a polynomial function on matrices annihilated by
infinitesimal conjugation is invariant under ordinary conjugation.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix MvPolynomial
open scoped Polynomial

variable {I K A : Type*} [Fintype I] [DecidableEq I] [CommRing K] [CommRing A] [Algebra K A]

/-- A derivative on one-variable polynomials composed with a matrix polynomial obeys
the directional derivative chain rule. -/
theorem matrixDirectionalDerivative_polynomial (p : MvPolynomial (I × I) K)
    (L : Matrix I I A[X]) :
    (MvPolynomial.aeval (fun a : I × I => L a.1 a.2) p).derivative =
      matrixDirectionalDerivative p L (L.map Polynomial.derivative) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.derivative_smul,
      Polynomial.derivative_one, smul_zero, matrixDirectionalDerivative_apply, pderiv_C,
      map_zero, mul_zero, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, matrixDirectionalDerivative_apply, mul_add, Finset.sum_add_distrib]
  | mul_X p x hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp,
      matrixDirectionalDerivative_apply, pderiv_mul, map_add, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [pderiv_X, Pi.single_apply, apply_ite, map_one, map_zero,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.map_apply]
      ring

omit [DecidableEq I] in
private theorem matrixPolynomialDerivative_mul (L M : Matrix I I A[X]) :
    (L * M).map Polynomial.derivative =
      L.map Polynomial.derivative * M + L * M.map Polynomial.derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Polynomial.derivative_mul,
    Finset.sum_add_distrib, Matrix.add_apply, add_comm]

omit [Fintype I] in
private theorem matrixTransvectionPolynomialDerivative (i j : I) :
    (Matrix.transvection i j (Polynomial.X : A[X])).map Polynomial.derivative =
      Matrix.single i j 1 := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply, map_add]
  split_ifs <;> simp

omit [Fintype I] in
private theorem matrixTransvectionNegPolynomialDerivative (i j : I) :
    (Matrix.transvection i j (-Polynomial.X : A[X])).map Polynomial.derivative =
      -Matrix.single i j 1 := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.map_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single, Matrix.of_apply, Matrix.neg_apply, map_add]
  split_ifs <;> simp

private theorem single_mul_transvection_of_ne (i j : I) (h : i ≠ j) (t : A) :
    Matrix.single i j 1 * Matrix.transvection i j t = Matrix.single i j 1 := by
  rw [Matrix.transvection, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h.symm, add_zero]

private theorem transvection_mul_single_of_ne (i j : I) (h : i ≠ j) (t : A) :
    Matrix.transvection i j t * Matrix.single i j 1 = Matrix.single i j 1 := by
  rw [Matrix.transvection, add_mul, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ h.symm, add_zero]

private theorem transvectionConjugation_derivative (L : Matrix I I A) (i j : I) (h : i ≠ j) :
    let W := Matrix.transvection i j Polynomial.X * L.map Polynomial.C *
        Matrix.transvection i j (-Polynomial.X)
    W.map Polynomial.derivative = Matrix.single i j 1 * W - W * Matrix.single i j 1 := by
  have hL : (L.map Polynomial.C).map Polynomial.derivative = 0 := by
    ext a b
    simp
  simp only [matrixPolynomialDerivative_mul, matrixTransvectionPolynomialDerivative,
    matrixTransvectionNegPolynomialDerivative, hL, mul_zero, add_zero, mul_neg,
    ← sub_eq_add_neg]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, single_mul_transvection_of_ne i j h]
  · simp only [mul_assoc, transvection_mul_single_of_ne i j h]

/-- Every infinitesimally invariant matrix polynomial is invariant under each transvection.
The hypothesis is used over the polynomial ring of the transvection parameter. -/
theorem matrixTransvection_invariant_of_infinitesimal [IsDomain A] [CharZero A]
    (p : MvPolynomial (I × I) K) (L : Matrix I I A) {i j : I} (hij : i ≠ j) (t : A)
    (h : ∀ W D : Matrix I I A[X], matrixDirectionalDerivative p W (D * W - W * D) = 0) :
    MvPolynomial.aeval
      (fun a : I × I => (Matrix.transvection i j t * L * Matrix.transvection i j (-t)) a.1 a.2) p =
      MvPolynomial.aeval (fun a : I × I => L a.1 a.2) p := by
  let W := Matrix.transvection i j Polynomial.X * L.map Polynomial.C *
        Matrix.transvection i j (-Polynomial.X)
  let f := MvPolynomial.aeval (fun a : I × I => W a.1 a.2) p
  have hf : f.derivative = 0 := by
    change (MvPolynomial.aeval (fun a : I × I => W a.1 a.2) p).derivative = _
    rw [matrixDirectionalDerivative_polynomial, transvectionConjugation_derivative L i j hij]
    exact h _ _
  have hval (a : A) : (W.map (Polynomial.evalRingHom a)) =
      Matrix.transvection i j a * L * Matrix.transvection i j (-a) := by
    change ((Matrix.transvection i j Polynomial.X * L.map Polynomial.C *
      Matrix.transvection i j (-Polynomial.X)).map (Polynomial.evalRingHom a)) = _
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 2 <;>
      (ext x y; simp [Matrix.transvection, Matrix.single, Matrix.one_apply] <;> split_ifs <;> simp)
  have hfval (a : A) : Polynomial.eval a f =
      MvPolynomial.aeval (fun b : I × I =>
        (Matrix.transvection i j a * L * Matrix.transvection i j (-a)) b.1 b.2) p := by
    have he : ((Polynomial.aeval a).restrictScalars K).comp
        (MvPolynomial.aeval (fun b : I × I => W b.1 b.2)) =
        MvPolynomial.aeval (fun b : I × I =>
          (Matrix.transvection i j a * L * Matrix.transvection i j (-a)) b.1 b.2) := by
      apply MvPolynomial.algHom_ext
      intro b
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.restrictScalars_apply, Polynomial.aeval_def]
      exact congrArg (fun M : Matrix I I A => M b.1 b.2) (hval a)
    exact DFunLike.congr_fun he p
  rw [← hfval t]
  have hz := hfval 0
  simp [Matrix.transvection] at hz
  rw [← hz, Polynomial.eq_C_of_derivative_eq_zero hf, Polynomial.eval_C, Polynomial.eval_C]

section Diagonal

variable [IsDomain K] [CharZero K]

omit [Fintype I] [IsDomain K] [CharZero K] in
private theorem coeff_X_mul_pderiv (p : MvPolynomial (I × I) K)
    (a : I × I) (m : (I × I) →₀ ℕ) :
    (X a * pderiv a p).coeff m = (m a : K) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, mul_add, hp, hq]
  | monomial s c =>
    rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul, coeff_monomial]
    split_ifs with h
    · subst s
      rfl
    · simp

/-- Infinitesimal diagonal invariance forces every monomial with nonzero coefficient
to have equal degree in row and column `i`, for each `i`. -/
theorem matrixMonomial_balanced_of_infinitesimal
    (p : MvPolynomial (I × I) K) (m : (I × I) →₀ ℕ) (hm : p.coeff m ≠ 0)
    (h : let G : Matrix I I (MvPolynomial (I × I) K) := of fun i j => X (i,j)
      ∀ D, matrixDirectionalDerivative p G (D * G - G * D) = 0)
    (i : I) : (∑ j, m (i,j)) = ∑ j, m (j,i) := by
  let G : Matrix I I (MvPolynomial (I × I) K) := of fun i j => X (i,j)
  let D : Matrix I I (MvPolynomial (I × I) K) := diagonal fun j => if j = i then 1 else 0
  have hD := h D
  change matrixDirectionalDerivative p G (D * G - G * D) = 0 at hD
  have hX : (fun b : I × I => X (b.1,b.2) : I × I → MvPolynomial (I × I) K) = X := by
    funext b
    cases b
    rfl
  simp only [matrixDirectionalDerivative_apply, G, D, of_apply, diagonal_mul, mul_diagonal,
    Matrix.sub_apply, sub_mul, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, hX,
    MvPolynomial.aeval_X_left, AlgHom.id_apply, Finset.sum_sub_distrib] at hD
  have hc := congrArg (MvPolynomial.coeffAddMonoidHom m) hD
  simp only [map_zero, map_sub, map_sum, apply_ite, coeffAddMonoidHom_apply, coeff_X_mul_pderiv,
    Fintype.sum_prod_type] at hc
  have hs : (∑ x : I, ∑ y : I, if x = i then (m (x,y) : K) * p.coeff m else 0) =
      ∑ y : I, (m (i,y) : K) * p.coeff m := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hs] at hc
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul] at hc
  have hc' : (↑(∑ j, m (i,j)) : K) = ↑(∑ j, m (j,i)) := by
    simpa only [Nat.cast_sum] using sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hm)
  exact Nat.cast_injective hc'

variable {F : Type*} [Field F] [Algebra K F]

omit [IsDomain K] [CharZero K] in
private theorem balancedDiagonalMonomial_eval (m : (I × I) →₀ ℕ) (c : K)
    (hbal : ∀ i : I, (∑ j, m (i,j)) = ∑ j, m (j,i))
    (d : I → F) (hd : ∀ i, d i ≠ 0) (L : Matrix I I F) :
    MvPolynomial.aeval
      (fun a : I × I => (diagonal d * L * diagonal (fun i => (d i)⁻¹)) a.1 a.2)
      (MvPolynomial.monomial m c) =
      MvPolynomial.aeval (fun a : I × I => L a.1 a.2) (MvPolynomial.monomial m c) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial,
    MvPolynomial.eval₂_monomial]
  have he (a : I × I) :
      (diagonal d * L * diagonal (fun i => (d i)⁻¹)) a.1 a.2 =
        d a.1 * L a.1 a.2 * (d a.2)⁻¹ := by rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [he, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib]
  have h₁ : (∏ a : I × I, d a.1 ^ m a) = ∏ i : I, d i ^ (∑ j, m (i,j)) := by
    simp only [Fintype.prod_prod_type, Finset.prod_pow_eq_pow_sum]
  have h₂ : (∏ a : I × I, ((d a.2)⁻¹) ^ m a) = (∏ i : I, d i ^ (∑ j, m (i,j)))⁻¹ := by
    simp only [Fintype.prod_prod_type, inv_pow, Finset.prod_inv_distrib]
    congr 1
    rw [Finset.prod_comm]
    simp only [Finset.prod_pow_eq_pow_sum, hbal]
  rw [h₁, h₂]
  have hp : (∏ i : I, d i ^ (∑ j, m (i,j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hd i)
  rw [mul_comm (∏ i : I, d i ^ (∑ j, m (i,j))), mul_assoc,
    mul_inv_cancel₀ hp, mul_one]

/-- A polynomial whose infinitesimal diagonal derivatives vanish is invariant
under every invertible diagonal conjugation, including after scalar extension. -/
theorem matrixDiagonal_invariant_of_infinitesimal
    (p : MvPolynomial (I × I) K) (d : I → F) (hd : ∀ i, d i ≠ 0) (L : Matrix I I F)
    (h : let G : Matrix I I (MvPolynomial (I × I) K) := of fun i j => X (i,j)
      ∀ D, matrixDirectionalDerivative p G (D * G - G * D) = 0) :
    MvPolynomial.aeval
      (fun a : I × I => (diagonal d * L * diagonal (fun i => (d i)⁻¹)) a.1 a.2) p =
      MvPolynomial.aeval (fun a : I × I => L a.1 a.2) p := by
  nth_rw 1 [p.as_sum]
  rw [map_sum]
  conv_rhs =>
    rw [p.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m hm =>
    balancedDiagonalMonomial_eval m (p.coeff m)
      (matrixMonomial_balanced_of_infinitesimal p m (MvPolynomial.mem_support_iff.mp hm) h)
      d hd L

/-- Infinitesimal conjugation invariance implies conjugation invariance over an
extension field. The polynomial hypothesis integrates the transvection subgroups. -/
theorem matrixConjugation_invariant_of_infinitesimal [CharZero F]
    (p : MvPolynomial (I × I) K) (U : Matrix I I F) (hU : U.det ≠ 0) (L : Matrix I I F)
    (hdiag : let G : Matrix I I (MvPolynomial (I × I) K) := of fun i j => X (i,j)
      ∀ D, matrixDirectionalDerivative p G (D * G - G * D) = 0)
    (hpoly : ∀ W D : Matrix I I F[X], matrixDirectionalDerivative p W (D * W - W * D) = 0) :
    MvPolynomial.aeval (fun a : I × I => (U * L * U⁻¹) a.1 a.2) p =
      MvPolynomial.aeval (fun a : I × I => L a.1 a.2) p := by
  let P (U : Matrix I I F) :=
    ∀ M : Matrix I I F, MvPolynomial.aeval (fun a : I × I => (U * M * U⁻¹) a.1 a.2) p =
      MvPolynomial.aeval (fun a : I × I => M a.1 a.2) p
  suffices P U from this L
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero P U hU
  · intro d hD M
    rw [Matrix.det_diagonal] at hD
    have hd (i : I) := Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i)
    have hi : (diagonal d)⁻¹ = diagonal (fun i => (d i)⁻¹) := by
      refine Matrix.inv_eq_right_inv ?_
      have he : (fun i => d i * (d i)⁻¹) = (fun _ : I => (1 : F)) :=
        funext fun i => mul_inv_cancel₀ (hd i)
      rw [Matrix.diagonal_mul_diagonal, he, Matrix.diagonal_one]
    rw [hi]
    exact matrixDiagonal_invariant_of_infinitesimal p d hd M hdiag
  · intro trans M
    have hi : trans.toMatrix⁻¹ = trans.inv.toMatrix := Matrix.inv_eq_right_inv trans.mul_inv
    rw [hi]
    exact matrixTransvection_invariant_of_infinitesimal p M trans.hij trans.c hpoly
  · intro A B _ _ ha hb M
    rw [Matrix.mul_inv_rev]
    have he : A * B * M * (B⁻¹ * A⁻¹) = A * (B * M * B⁻¹) * A⁻¹ := by simp [mul_assoc]
    rw [he, ha (B * M * B⁻¹), hb M]

end Diagonal

end QuantumCharacteristicIdentities
