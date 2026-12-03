module

public import QuantumCharacteristicIdentities.RTTInvertibleBialgebra
public import QuantumCharacteristicIdentities.AntipodeCriterion
public import QuantumCharacteristicIdentities.RTTHopf
public import QuantumCharacteristicIdentities.RTTTrace

/-! # Verifying the Hopf structure of the invertible RTT algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT.Invertible

open scoped BigOperators TensorProduct
open Coalgebra WithConv

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

/-- The universal matrix in the inverse-adjoined bialgebra is multiplicative. -/
theorem generators_multiplicative (R : Matrix (I × I) (I × I) K) :
    RTT.Multiplicative (K := K) (generators R) :=
  ⟨coproduct_generators R, counit_generators R⟩

/-- Transposing the inverse restores the ordinary matrix coproduct order. -/
theorem inversesTranspose_multiplicative (R : Matrix (I × I) (I × I) K) :
    RTT.Multiplicative (K := K) (inverses R).transpose := by
  constructor
  · intro i j
    exact coproduct_inverses R j i
  · intro i j
    rw [Matrix.transpose_apply]
    change counit R (inverses R j i) = _
    simp [counit_inverses, Matrix.one_apply, eq_comm]

/-- The two inverse-matrix families generate the quotient algebra. -/
theorem adjoin_two_matrices_eq_top (R : Matrix (I × I) (I × I) K) :
    _root_.Algebra.adjoin K
      (Set.range (fun a : I × I => generators R a.1 a.2) ∪
        Set.range (fun a : I × I => inverses R a.1 a.2)) = ⊤ := by
  let q := quotientHom R
  have hs : (Set.range (fun a : I × I => generators R a.1 a.2) ∪
        Set.range (fun a : I × I => inverses R a.1 a.2)) =
      q '' Set.range (FreeAlgebra.ι K : Generator I → _) := by
    ext x
    constructor
    · rintro (⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
      · exact ⟨_, ⟨(false,i,j), rfl⟩, rfl⟩
      · exact ⟨_, ⟨(true,i,j), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨b,i,j⟩, rfl⟩, rfl⟩
      cases b
      · exact Or.inl ⟨(i,j), rfl⟩
      · exact Or.inr ⟨(i,j), rfl⟩
  rw [hs, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, _root_.Algebra.map_top]
  exact RingCon.range_mkₐ

/-- A scalar-linear antihomomorphism exchanging the generator matrix and
its inverse is a Hopf antipode when its image of the inverse matrix obeys
the reversed inverse identities. -/
abbrev hopfAlgebraOfAntihom (R : Matrix (I × I) (I × I) K)
    (σ : Algebra R →ₐ[K] (Algebra R)ᵐᵒᵖ)
    (hT : Trace.antipodeEntries σ (generators R) = inverses R)
    (hQS : (Trace.antipodeEntries σ (inverses R)).transpose * (inverses R).transpose = 1)
    (hSQ : (inverses R).transpose * (Trace.antipodeEntries σ (inverses R)).transpose = 1) :
    HopfAlgebra K (Algebra R) := by
  refine hopfAlgebraOfAntipodeGenerators σ _ (adjoin_two_matrices_eq_top R) ?_
  rintro x (⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩)
  · let repr : Coalgebra.Repr K (generators R i j) I :=
      ⟨Finset.univ, fun k => generators R i k, fun k => generators R k j, (coproduct_generators R i j).symm⟩
    have hS (a b : I) : antiLinear σ (generators R a b) = inverses R a b :=
      congrArg (fun M : Matrix I I (Algebra R) => M a b) hT
    have hleft := congrArg (fun M : Matrix I I (Algebra R) => M i j) (inverses_mul_generators R)
    have hright := congrArg (fun M : Matrix I I (Algebra R) => M i j) (generators_mul_inverses R)
    change (toConv (antiLinear σ) * toConv LinearMap.id : WithConv (_ →ₗ[K] _))
        (generators R i j) = _ ∧
      (toConv LinearMap.id * toConv (antiLinear σ) : WithConv (_ →ₗ[K] _))
        (generators R i j) = _
    rw [repr.convMul_apply, repr.convMul_apply]
    have hc : Coalgebra.counit (R := K) (generators R i j) = (1 : Matrix I I K) i j :=
      (generators_multiplicative R).counit i j
    rw [hc]
    by_cases hij : i = j <;>
      simpa [repr, hS, Matrix.mul_apply, Matrix.one_apply, hij] using
        And.intro hleft hright
  · let repr : Coalgebra.Repr K (inverses R i j) I :=
      ⟨Finset.univ, fun k => inverses R k j, fun k => inverses R i k, (coproduct_inverses R i j).symm⟩
    have hS (a b : I) : antiLinear σ (inverses R a b) = Trace.antipodeEntries σ (inverses R) a b := rfl
    have hleft := congrArg (fun M : Matrix I I (Algebra R) => M j i) hQS
    have hright := congrArg (fun M : Matrix I I (Algebra R) => M j i) hSQ
    change (toConv (antiLinear σ) * toConv LinearMap.id : WithConv (_ →ₗ[K] _))
        (inverses R i j) = _ ∧
      (toConv LinearMap.id * toConv (antiLinear σ) : WithConv (_ →ₗ[K] _))
        (inverses R i j) = _
    rw [repr.convMul_apply, repr.convMul_apply]
    have hc : Coalgebra.counit (R := K) (inverses R i j) = (1 : Matrix I I K) j i :=
      (inversesTranspose_multiplicative R).counit j i
    rw [hc]
    by_cases hij : i = j
    · subst j
      simpa [repr, hS, Matrix.mul_apply] using And.intro hleft hright
    · simpa [repr, hS, Matrix.mul_apply, Matrix.one_apply, hij, Ne.symm hij] using
        And.intro hleft hright

end QuantumCharacteristicIdentities.RTT.Invertible
