module

public import QuantumCharacteristicIdentities.RightTrace
import Mathlib.Data.Matrix.Basis

/-! # The product of the closedness weights B and C -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K I : Type*} [CommSemiring K] [Fintype I] [DecidableEq I]

private theorem mul_liftFirst_single_entry (R : Matrix (I × I) (I × I) K)
    (x y a b i j : I) :
    (R * liftFirst (Matrix.single x y 1 : Matrix I I K) : Matrix (I × I) (I × I) K)
      (a, j) (b, i) = if b = y then R (a, j) (x, i) else 0 := by
  by_cases h : b = y
  · subst b
    simp [Matrix.mul_apply, liftFirst, Matrix.single, Fintype.sum_prod_type, mul_ite]
  · have h' : y ≠ b := Ne.symm h
    simp [Matrix.mul_apply, liftFirst, Matrix.single, h, h']

private theorem mul_liftFirst_single_mul_entry (R S : Matrix (I × I) (I × I) K)
    (x y a b i j : I) :
    (R * liftFirst (Matrix.single x y 1 : Matrix I I K) * S : Matrix (I × I) (I × I) K)
      (a, j) (b, i) = ∑ z, R (a, j) (x, z) * S (y, z) (b, i) := by
  simp only [Matrix.mul_apply (N := S), Fintype.sum_prod_type, mul_liftFirst_single_entry,
    ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem weighted_single (C : Matrix I I K) (x y : I) :
    weighted C (Matrix.single x y 1 : Matrix I I K) = C y x := by
  rw [weighted, Finset.sum_eq_single y]
  · simp [Matrix.single, mul_ite]
  · intro a _ h
    simp [Matrix.single, Ne.symm h]
  · simp

private theorem conjugation_coefficient (C : Matrix I I K) (R S : Matrix (I × I) (I × I) K)
    (h : ∀ X : Matrix I I K, partial₂ C (R * liftFirst X * S) = scalarDiag (weighted C X))
    (x y a b : I) :
    (∑ i, ∑ j, ∑ z, C i j * (R (a, j) (x, z) * S (y, z) (b, i))) =
      if a = b then C y x else 0 := by
  have he := congrArg (fun M : Matrix I I K => M a b) (h (Matrix.single x y 1))
  simpa only [partial₂, Algebra.algebraMap_self, RingHom.id_apply, mul_liftFirst_single_mul_entry,
    Finset.mul_sum, scalarDiag, weighted_single] using he

private theorem solve_closed_column (R inv : Matrix (I × I) (I × I) K)
    (hInv : inv * firstTransposeUnbraided R = 1)
    (f g : Matrix (I × I) Unit K) (h : firstTransposeUnbraided R * f = g) :
    f = inv * g := by
  rw [← h, ← Matrix.mul_assoc, hInv, Matrix.one_mul]

/-- The forward conjugate trace (2.14) gives the product CB on tracing the
inverse braiding, using the closedness inverse to isolate the coefficients. -/
theorem partial₂_inverse_eq_weight_mul_rightWeight (C : Matrix I I K)
    (R S inv : Matrix (I × I) (I × I) K) (hInv : inv * firstTransposeUnbraided R = 1)
    (h : ∀ X : Matrix I I K, partial₂ C (R * liftFirst X * S) = scalarDiag (weighted C X)) :
    partial₂ C S = C * rightWeightOfInverse inv := by
  ext y b
  let f : Matrix (I × I) Unit K := fun p _ => ∑ i, C i p.1 * S (y, p.2) (b, i)
  let g : Matrix (I × I) Unit K := fun p _ => if p.2 = b then C y p.1 else 0
  have hw : firstTransposeUnbraided R * f = g := by
    ext ⟨x, a⟩ ⟨⟩
    change (∑ p : I × I, R (a, p.1) (x, p.2) *
       (∑ i, C i p.1 * S (y, p.2) (b, i))) = if a = b then C y x else 0
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, ∑ z, ∑ i, C i j * (R (a, j) (x, z) * S (y, z) (b, i)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun i _ => ?_
        ac_rfl
      _ = ∑ j, ∑ i, ∑ z, C i j * (R (a, j) (x, z) * S (y, z) (b, i)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ z, C i j * (R (a, j) (x, z) * S (y, z) (b, i)) :=
        Finset.sum_comm
      _ = _ := conjugation_coefficient C R S h x y a b
  have hdiag (z : I) :
      (∑ i, C i z * S (y, z) (b, i)) = ∑ x, inv (z, z) (x, b) * C y x := by
    have he := congrArg (fun M : Matrix (I × I) Unit K => M (z, z) ())
      (solve_closed_column R inv hInv f g hw)
    change (∑ i, C i z * S (y, z) (b, i)) =
      ∑ p : I × I, inv (z, z) p * (if p.2 = b then C y p.1 else 0) at he
    simpa [Fintype.sum_prod_type, mul_ite] using he
  simp only [partial₂, Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply,
    rightWeightOfInverse, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ z, ∑ x, inv (z, z) (x, b) * C y x := Finset.sum_congr rfl fun z _ => hdiag z
    _ = _ := by rw [Finset.sum_comm]; simp only [mul_comm]

/-- The reverse sign in (2.14) gives the product BC in the same trace. -/
theorem partial₂_inverse_eq_rightWeight_mul_weight (C : Matrix I I K)
    (R S inv : Matrix (I × I) (I × I) K) (hInv : inv * firstTransposeUnbraided R = 1)
    (h : ∀ X : Matrix I I K, partial₂ C (S * liftFirst X * R) = scalarDiag (weighted C X)) :
    partial₂ C S = rightWeightOfInverse inv * C := by
  ext a x
  let f : Matrix (I × I) Unit K := fun p _ => ∑ j, C p.2 j * S (a, j) (x, p.1)
  let g : Matrix (I × I) Unit K := fun p _ => if a = p.1 then C p.2 x else 0
  have hw : firstTransposeUnbraided R * f = g := by
    ext ⟨b, y⟩ ⟨⟩
    change (∑ p : I × I, R (y, p.1) (b, p.2) *
       (∑ j, C p.2 j * S (a, j) (x, p.1))) = if a = b then C y x else 0
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ = ∑ i, ∑ z, ∑ j, C i j * (S (a, j) (x, z) * R (y, z) (b, i)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ac_rfl
      _ = ∑ i, ∑ j, ∑ z, C i j * (S (a, j) (x, z) * R (y, z) (b, i)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := conjugation_coefficient C S R h x y a b
  have hdiag (i : I) :
      (∑ j, C i j * S (a, j) (x, i)) = ∑ y, inv (i, i) (a, y) * C y x := by
    have he := congrArg (fun M : Matrix (I × I) Unit K => M (i, i) ())
      (solve_closed_column R inv hInv f g hw)
    change (∑ j, C i j * S (a, j) (x, i)) =
      ∑ p : I × I, inv (i, i) p * (if a = p.1 then C p.2 x else 0) at he
    simpa [Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel] using he
  simp only [partial₂, Algebra.algebraMap_self, RingHom.id_apply, Matrix.mul_apply,
    rightWeightOfInverse, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ y, inv (i, i) (a, y) * C y x := Finset.sum_congr rfl fun i _ => hdiag i
    _ = _ := Finset.sum_comm

omit [DecidableEq I] in
/-- The two contractions of the inverse partial transpose have equal trace. -/
theorem trace_rightWeightOfInverse_eq_trace_weightOfInverse
    (inv : Matrix (I × I) (I × I) K) :
    Matrix.trace (rightWeightOfInverse inv) = Matrix.trace (weightOfInverse inv) := by
  simp only [Matrix.trace, Matrix.diag_apply, rightWeightOfInverse, weightOfInverse]
  exact Finset.sum_comm

section Ring

variable {F : Type*} [CommRing F]

private theorem partial₂_one (C : Matrix I I F) :
    partial₂ C (1 : Matrix (I × I) (I × I) F) = Matrix.trace C • 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [partial₂, Matrix.one_apply, Prod.ext_iff, mul_ite, Matrix.trace]
  · simp [partial₂, Prod.ext_iff, h]

omit [Fintype I] [DecidableEq I] in
private theorem mapScalar_self (M : Matrix (I × I) (I × I) F) : mapScalar (A := F) M = M := by
  ext i j
  simp [mapScalar]

/-- The two inverse-partial-transpose weights have the same scalar product
in both orders. This is the conclusion following (2.10) in the paper. -/
theorem weights_product_eq_scalar_of_hecke
    (R S inv : Matrix (I × I) (I × I) F) (δ : F)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (hS : S = R - δ • 1) :
    let C := weightOfInverse inv
    let B := rightWeightOfInverse inv
    let ν := 1 - δ * Matrix.trace C
    B * C = ν • 1 ∧ C * B = ν • 1 := by
  let C := weightOfInverse inv
  have hmarkov : partial₂ C R = 1 := by
    simpa only [mapScalar_self] using partial₂_R_eq_one_of_closed (A := F) R inv hRight
  have hforward (X : Matrix I I F) :
      partial₂ C (R * liftFirst X * S) = scalarDiag (weighted C X) := by
    simpa only [mapScalar_self] using forward_conjugation_of_closed R S inv hRS hSR hLeft hRight hBraid X
  have hreverse (X : Matrix I I F) :
      partial₂ C (S * liftFirst X * R) = scalarDiag (weighted C X) :=
    (reverse_conjugation_of_hecke C X R S δ hS hmarkov).trans (hforward X)
  have ht : partial₂ C S = (1 - δ * Matrix.trace C) • 1 := by
    rw [hS, partial₂_sub, partial₂_smul, hmarkov, partial₂_one, smul_smul, sub_smul, one_smul]
  exact ⟨(partial₂_inverse_eq_rightWeight_mul_weight C R S inv hLeft hreverse).symm.trans ht,
    (partial₂_inverse_eq_weight_mul_rightWeight C R S inv hLeft hforward).symm.trans ht⟩

end Ring

section Field

variable {F : Type*} [Field F]

/-- At even rank p, the trace normalization of (2.24) gives the factor
q^(-2p) for both products and hence compatible inverses for B and C. -/
theorem weights_product_eq_inverse_power
    (q : F) (hq : q ≠ 0) (p : ℕ) (hp : 0 < p)
    (R S inv : Matrix (I × I) (I × I) F)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (hS : S = R - (q - q⁻¹) • 1)
    (htrace : Matrix.trace (weightOfInverse inv) = qInteger q p / q ^ p) :
    let C := weightOfInverse inv
    let B := rightWeightOfInverse inv
    B * C = ((q⁻¹) ^ 2) ^ p • 1 ∧ C * B = ((q⁻¹) ^ 2) ^ p • 1 := by
  have hγ : qInteger q p / q ^ p = q⁻¹ * newtonWeight q p := by
    have he : p - 1 + 1 = p := by omega
    have hpow : q ^ p = q * q ^ (p - 1) := by rw [← pow_succ', he]
    apply (div_eq_iff (pow_ne_zero _ hq)).2
    rw [qInteger, hpow, mul_assoc, mul_comm (newtonWeight q p), ← mul_assoc q⁻¹,
      ← mul_assoc q⁻¹ q, inv_mul_cancel₀ hq, one_mul]
  have hδ : (q - q⁻¹) * q⁻¹ = 1 - (q⁻¹) ^ 2 := by
    rw [sub_mul, mul_inv_cancel₀ hq, pow_two]
  have hν : 1 - (q - q⁻¹) * Matrix.trace (weightOfInverse inv) = ((q⁻¹) ^ 2) ^ p := by
    rw [htrace, hγ, ← mul_assoc, hδ, mul_comm _ (newtonWeight q p),
      newtonWeight_mul_one_sub, sub_sub_cancel]
  simpa only [hν] using
    weights_product_eq_scalar_of_hecke R S inv (q - q⁻¹) hRS hSR hLeft hRight hBraid hS

end Field

end QuantumCharacteristicIdentities.Trace
