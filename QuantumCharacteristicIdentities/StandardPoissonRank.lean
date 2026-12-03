module

public import QuantumCharacteristicIdentities.CenterSpecialization
public import QuantumCharacteristicIdentities.StandardPoisson
public import QuantumCharacteristicIdentities.StandardPoissonCyclic

/-! # Hamiltonian directions of the generic reflection matrix

The reflection Hamiltonian distribution agrees over the rational-function field
with the tangent space of the generic conjugacy class. The lower dimension bound
comes from diagonal specialization, and the upper bound comes from the cyclic
matrix computation of the centralizer.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {I A B : Type*} [Fintype I] [LinearOrder I] [CommRing A] [CommRing B]

omit [Fintype I] in
@[simp] theorem reflectionPoissonWeight_map (f : A →+* B) (i j : I) :
    f (reflectionPoissonWeight i j) = reflectionPoissonWeight i j := by
  by_cases h : i = j <;> by_cases h' : i < j <;> simp [reflectionPoissonWeight, h, h']
  exact map_ofNat f 2

/-- Computing the first-order reflection tensor commutes with change of coefficients. -/
theorem reflectionPoissonMatrix_map (L : Matrix I I A) (f : A →+* B) :
    (reflectionPoissonMatrix L).map f = reflectionPoissonMatrix (L.map f) := by
  ext a b
  by_cases h₁ : a.1 = b.2 <;> by_cases h₂ : b.1 = a.2 <;>
    simp [Matrix.map_apply, reflectionPoissonMatrix, h₁, h₂, map_sum]

variable {K : Type*} [Field K] {n : ℕ}

/-- Contract the first-order reflection tensor with a covector in entry coordinates. -/
def reflectionPoissonLinear (L : Matrix (Fin n) (Fin n) K) :
    (Fin n × Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
  ((LinearEquiv.curry K K (Fin n) (Fin n)).trans (Matrix.ofLinearEquiv K)).toLinearMap ∘ₗ
    (reflectionPoissonMatrix L).mulVecLin

theorem reflectionPoissonLinear_finrank_range (L : Matrix (Fin n) (Fin n) K) :
    Module.finrank K (reflectionPoissonLinear L).range = (reflectionPoissonMatrix L).rank := by
  rw [reflectionPoissonLinear, LinearMap.range_comp, LinearEquiv.finrank_map_eq, Matrix.rank]

theorem reflectionPoissonLinear_range_le (L : Matrix (Fin n) (Fin n) K) :
    (reflectionPoissonLinear L).range ≤ (matrixCommutatorLinear L).range := by
  rintro _ ⟨v, rfl⟩
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => v (j,i)
  refine ⟨reflectionHamiltonianFactor L B, ?_⟩
  exact (reflectionHamiltonianDirection_eq_commutator L B).symm

private theorem card_offDiagonal (n : ℕ) :
    Fintype.card {a : Fin n × Fin n // a.1 ≠ a.2} = n * n - n := by
  let e : {a : Fin n × Fin n // a.1 = a.2} ≃ Fin n :=
    { toFun := fun a => a.1.1
      invFun := fun i => ⟨(i,i), rfl⟩
      left_inv := fun a => Subtype.ext (Prod.ext rfl a.2)
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl (fun a : Fin n × Fin n => a.1 = a.2), Fintype.card_prod,
    Fintype.card_congr e, Fintype.card_fin]

/-- The Hamiltonian image at the generic matrix is the whole commutator image. -/
theorem reflectionPoissonLinear_generic_range [CharZero K] :
    (reflectionPoissonLinear (matrixGeneric K n)).range =
      (matrixCommutatorLinear (matrixGeneric K n)).range := by
  apply Submodule.eq_of_le_of_finrank_le (reflectionPoissonLinear_range_le _)
  rw [reflectionPoissonLinear_finrank_range, matrixGeneric_commutator_finrank]
  let I := Fin n
  let T := MvPolynomial (I × I) K
  let F := FractionRing T
  let G := matrixCoordinates K n
  let d : I → K := fun i => (i.val + 1 : ℕ)
  let f : T →ₐ[K] K := MvPolynomial.aeval fun a => Matrix.diagonal d a.1 a.2
  have hf : G.map f = Matrix.diagonal d := by
    ext i j
    exact MvPolynomial.aeval_X (fun a : I × I => Matrix.diagonal d a.1 a.2) (i,j)
  have hd (i : I) : d i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hinj : Function.Injective d := fun i j h =>
    Fin.ext (Nat.succ.inj (Nat.cast_injective h))
  have hr := rank_map_le_of_split_specialization (algebraMap T F)
    (IsFractionRing.injective T F) f.toRingHom MvPolynomial.C
    (fun k => (MvPolynomial.aeval_C _ k).trans (Algebra.algebraMap_self_apply k))
    (reflectionPoissonMatrix G)
  change ((reflectionPoissonMatrix G).map f.toRingHom).rank ≤
    ((reflectionPoissonMatrix G).map (algebraMap T F)).rank at hr
  rw [reflectionPoissonMatrix_map, reflectionPoissonMatrix_map] at hr
  change (reflectionPoissonMatrix (G.map f)).rank ≤ (reflectionPoissonMatrix (matrixGeneric K n)).rank at hr
  rw [hf, reflectionPoissonMatrix_eq_linearMatrix,
    standardReflectionLinearMatrix_diagonal_rank d hd hinj (by norm_num), card_offDiagonal] at hr
  exact hr

/-- The generic Hamiltonian rank is the number of off-diagonal matrix coordinates. -/
theorem reflectionPoissonMatrix_generic_rank [CharZero K] :
    (reflectionPoissonMatrix (matrixGeneric K n)).rank = n * n - n := by
  rw [← reflectionPoissonLinear_finrank_range, reflectionPoissonLinear_generic_range,
    matrixGeneric_commutator_finrank]

end QuantumCharacteristicIdentities
