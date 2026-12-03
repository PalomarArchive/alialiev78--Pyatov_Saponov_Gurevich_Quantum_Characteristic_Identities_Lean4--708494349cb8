module

public import QuantumCharacteristicIdentities.SemiclassicalDiagonal
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Hamiltonian directions for the standard reflection bracket

The first-order coefficients of the reflection equation define a polynomial
biderivation. Its Hamiltonian directions factor through matrix commutators.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped BigOperators

variable {I A : Type*} [Fintype I] [LinearOrder I] [CommRing A]

/-- The diagonal weight of the infinitesimal braid, over a commutative ring. -/
def reflectionPoissonWeight (i j : I) : A :=
  if i = j then 1 else if i < j then 2 else 0

omit [Fintype I] in
theorem reflectionPoissonWeight_add_swap (i j : I) :
    reflectionPoissonWeight (A := A) i j + reflectionPoissonWeight j i = 2 := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [reflectionPoissonWeight, h, h.ne, h.ne', h.not_gt]
  · simp [reflectionPoissonWeight]; ring
  · simp [reflectionPoissonWeight, h, h.ne, h.ne', h.not_gt]

/-- The first-order reflection tensor, indexed by the coordinate entries it pairs. -/
def reflectionPoissonMatrix (L : Matrix I I A) : Matrix (I × I) (I × I) A :=
  of fun a b =>
    (reflectionPoissonWeight a.1 b.1 - reflectionPoissonWeight a.2 b.2) *
      L a.1 b.2 * L b.1 a.2 +
    (if a.1 = b.2 then
      ∑ s, L b.1 s * reflectionPoissonWeight s a.1 * L s a.2 else 0) -
    (if b.1 = a.2 then
      ∑ s, L a.1 s * reflectionPoissonWeight s b.1 * L s b.2 else 0)

theorem reflectionPoissonMatrix_skew (L : Matrix I I A) (a b : I × I) :
    reflectionPoissonMatrix L a b = -reflectionPoissonMatrix L b a := by
  have h (i j : I) :
      reflectionPoissonWeight (A := A) j i = 2 - reflectionPoissonWeight i j :=
    eq_sub_of_add_eq (by rw [add_comm, reflectionPoissonWeight_add_swap])
  simp only [reflectionPoissonMatrix, Matrix.of_apply]
  rw [h a.1 b.1, h a.2 b.2]
  ring

omit [Fintype I] in
private theorem reflectionSwap_apply {K : Type*} [Field K] (a b : I × I) :
    standardR (1 : K) a b = if a = b.swap then 1 else 0 := by
  simp [standardR_apply, Prod.swap]

private theorem firstLeg_mul_swap_apply {K : Type*} [Field K] (L : Matrix I I K)
    (a b : I × I) : (Reflection.firstLeg L * standardR (1 : K) : Matrix (I × I) (I × I) K) a b = Reflection.firstLeg L a b.swap := by
  simp [Matrix.mul_apply, reflectionSwap_apply, mul_ite]

private theorem swap_mul_apply {K : Type*} [Field K] (M : Matrix (I × I) (I × I) K)
    (a b : I × I) : (standardR 1 * M : Matrix (I × I) (I × I) K) a b = M a.swap b := by
  have h (i : I × I) : a = i.swap ↔ i = a.swap := by
    constructor <;> intro e <;> rw [e, Prod.swap_swap]
  simp [Matrix.mul_apply, reflectionSwap_apply, h, ite_mul]

private theorem firstLeg_mul_swap_mul_firstLeg_apply {K : Type*} [Field K] (L : Matrix I I K)
    (i k j l : I) :
    (Reflection.firstLeg L * standardR (1 : K) * Reflection.firstLeg L :
      Matrix (I × I) (I × I) K) (i, k) (j, l) =
      L i l * L k j := by
  rw [Matrix.mul_apply]
  simp [firstLeg_mul_swap_apply, Reflection.firstLeg, Fintype.sum_prod_type, ite_mul, mul_ite]

private theorem firstLeg_mul_weight_mul_firstLeg_apply {K : Type*} [Field K] (L : Matrix I I K)
    (i k j l : I) :
    (Reflection.firstLeg L * diagonal standardBraidLinearWeight * Reflection.firstLeg L :
      Matrix (I × I) (I × I) K) (i, k) (j, l) =
      if k = l then ∑ s, L i s * reflectionPoissonWeight s k * L s j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : k = l
  · subst l
    simp [Matrix.mul_diagonal, Reflection.firstLeg, Fintype.sum_prod_type,
      standardBraidLinearWeight, reflectionPoissonWeight, ite_mul, mul_ite]
  · simp [Matrix.mul_diagonal, Reflection.firstLeg, Fintype.sum_prod_type, ite_mul, mul_ite, h]

/-- The explicit tensor agrees with the linear part of the Laurent relation. -/
theorem reflectionPoissonMatrix_eq_linearMatrix {K : Type*} [Field K] (L : Matrix I I K) :
    reflectionPoissonMatrix L = standardReflectionLinearMatrix L := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change _ = standardReflectionLinearTerm L (i,k) (j,l)
  simp only [standardReflectionLinearTerm, Matrix.add_apply, Matrix.sub_apply]
  rw [show diagonal standardBraidLinearWeight * Reflection.firstLeg L * standardR (1 : K) *
        Reflection.firstLeg L = diagonal standardBraidLinearWeight *
          (Reflection.firstLeg L * standardR (1 : K) * Reflection.firstLeg L) by
          simp only [mul_assoc],
      show standardR (1 : K) * Reflection.firstLeg L * diagonal standardBraidLinearWeight *
        Reflection.firstLeg L = standardR (1 : K) *
          (Reflection.firstLeg L * diagonal standardBraidLinearWeight * Reflection.firstLeg L) by
          simp only [mul_assoc]]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, firstLeg_mul_swap_mul_firstLeg_apply,
    swap_mul_apply, firstLeg_mul_weight_mul_firstLeg_apply, Prod.swap_prod_mk]
  have hright :
      (Reflection.firstLeg L * diagonal standardBraidLinearWeight * Reflection.firstLeg L *
        standardR (1 : K) : Matrix (I × I) (I × I) K) (i,k) (j,l) =
      (Reflection.firstLeg L * diagonal standardBraidLinearWeight * Reflection.firstLeg L :
        Matrix (I × I) (I × I) K) (i,k) (l,j) := by
    simp [Matrix.mul_apply, reflectionSwap_apply, mul_ite]
  rw [hright, firstLeg_mul_weight_mul_firstLeg_apply]
  unfold reflectionPoissonMatrix
  simp only [Matrix.of_apply, standardBraidLinearWeight, reflectionPoissonWeight]
  ring

/-- The weighted triangular operator, and its transposed weight, in the
factorization of reflection Hamiltonian directions. -/
def reflectionHamiltonianFactor (L B : Matrix I I A) : Matrix I I A :=
  of fun i j =>
    reflectionPoissonWeight i j * (L * B) i j +
    reflectionPoissonWeight j i * (B * L) i j

/-- The coordinate contraction against a covector, represented in the trace
pairing by its transposed matrix. -/
def reflectionHamiltonianDirection (L B : Matrix I I A) : Matrix I I A :=
  of fun i j => ∑ a : I × I, reflectionPoissonMatrix L (i,j) a * B a.2 a.1

/-- Every reflection Hamiltonian vector is tangent to ordinary conjugation. -/
theorem reflectionHamiltonianDirection_eq_commutator (L B : Matrix I I A) :
    reflectionHamiltonianDirection L B =
      reflectionHamiltonianFactor L B * L - L * reflectionHamiltonianFactor L B := by
  ext i j
  simp only [reflectionHamiltonianDirection, reflectionHamiltonianFactor, reflectionPoissonMatrix,
    Matrix.of_apply, Matrix.sub_apply, Fintype.sum_prod_type, Matrix.mul_apply, sub_mul,
    add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h₁ : (∑ x, ∑ y, reflectionPoissonWeight i x * L i y * L x j * B y x) =
      ∑ x, reflectionPoissonWeight i x * (∑ y, L i y * B y x) * L x j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h₂ : (∑ x, ∑ y, reflectionPoissonWeight j y * L i y * L x j * B y x) =
      ∑ y, L i y * (reflectionPoissonWeight j y * ∑ x, B y x * L x j) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have h₃ : (∑ x, ∑ y, (if i = y then ∑ s, L x s * reflectionPoissonWeight s i * L s j else 0) *
        B y x) = ∑ y, reflectionPoissonWeight y i * (∑ x, B i x * L x y) * L y j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have h₄ : (∑ x, ∑ y, (if x = j then ∑ s, L i s * reflectionPoissonWeight s x * L s y else 0) *
        B y x) = ∑ x, L i x * (reflectionPoissonWeight x j * ∑ y, L x y * B y j) := by
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h₁, h₂, h₃, h₄]
  ring

end QuantumCharacteristicIdentities
