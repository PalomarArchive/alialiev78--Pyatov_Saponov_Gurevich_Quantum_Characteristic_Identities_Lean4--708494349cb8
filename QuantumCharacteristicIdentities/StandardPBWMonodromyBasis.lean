module

public import QuantumCharacteristicIdentities.StandardMonodromyTransfer
public import QuantumCharacteristicIdentities.StandardPBWMonodromyLimit

/-! # The ordered Laurent PBW basis from braid monodromy -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped LaurentPolynomial
open Module

noncomputable section

variable {K I : Type*} [Field K] [CharZero K] [LinearOrder I] [Fintype I]

omit [CharZero K] in
private theorem laurentDelta_ne_zero :
    unitDelta (laurentParameter (K := K)) ≠ 0 := by
  change (LaurentPolynomial.T 1 : K[T;T⁻¹]) - LaurentPolynomial.T (-1) ≠ 0
  intro hd
  have h := congrArg LaurentPolynomial.degree (sub_eq_zero.mp hd)
  simp only [LaurentPolynomial.degree_T] at h
  norm_num at h

/-- Monodromy separates the ordered words over the Laurent parameter ring. -/
theorem laurentOrderedWords_linearIndependent :
    LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I)) :=
  laurentOrderedWords_linearIndependent_of_coproductTests
    laurentQuantumMonodromy laurentQuantumMonodromyCorrection
    laurentQuantumMonodromy_satisfies (unitDelta laurentParameter)
    laurentDelta_ne_zero laurentQuantumMonodromy_eq_one_add_correction laurentQuantumMonodromyCorrection_eval

/-- The ordered words are a PBW basis of the Laurent reflection equation algebra. -/
def laurentOrderedBasis :
    Basis (OrderedWord I) K[T;T⁻¹] (StandardLaurentReflection K I) := by
  apply Basis.mk laurentOrderedWords_linearIndependent
  rw [range_laurentOrderedWords, laurentOrderedWordSpan_eq_top]

@[simp] theorem laurentOrderedBasis_apply (w : OrderedWord I) :
    laurentOrderedBasis (K := K) w = laurentOrderedWords (K := K) w := by
  unfold laurentOrderedBasis
  exact Basis.mk_apply _ _ _

instance laurentReflection_free : Module.Free K[T;T⁻¹] (StandardLaurentReflection K I) :=
  Module.Free.of_basis laurentOrderedBasis

end

end QuantumCharacteristicIdentities.StandardPBW
