module

public import QuantumCharacteristicIdentities.StandardPBWCriterion
public import QuantumCharacteristicIdentities.StandardPBWMonodromyBasis
public import QuantumCharacteristicIdentities.IndependenceReflectionBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Scalar extension of the ordered-word basis -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Module
open scoped LaurentPolynomial

variable {K I : Type*} [Field K] [LinearOrder I] [Fintype I]

/-- The ordered basis from a proof of Laurent word independence. -/
noncomputable def laurentOrderedBasisOfIndependent
    (h : LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I))) :
    Basis (OrderedWord I) K[T;T⁻¹] (StandardLaurentReflection K I) :=
  Basis.mk h (by rw [range_laurentOrderedWords, laurentOrderedWordSpan_eq_top])

@[simp] theorem laurentOrderedBasisOfIndependent_apply
    (h : LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I))) (w : OrderedWord I) :
    laurentOrderedBasisOfIndependent h w = laurentOrderedWords (K := K) w :=
  Basis.mk_apply _ _ _

section BaseChange

variable {C S J : Type*} [CommRing C] [CommRing S] [Algebra C S] [LinearOrder J] [Fintype J]

theorem baseChangeMap_wordProduct (R : Matrix (J × J) (J × J) C) (w : List (J × J)) :
    Reflection.baseChangeMap (S := S) R (wordProduct (Reflection.generators R) w) =
      wordProduct (Reflection.generators (R.map (algebraMap C S))) w := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    change Reflection.baseChangeMap (S := S) R
      (Reflection.generators R a.1 a.2 * wordProduct (Reflection.generators R) w) = _
    rw [map_mul, ih, Reflection.baseChangeMap_generators]
    rfl

/-- A basis given by ordered words descends along any scalar specialization;
the resulting basis vectors are the same ordered words in the new braid. -/
theorem baseChange_orderedWords_linearIndependent
    (R : Matrix (J × J) (J × J) C) (R' : Matrix (J × J) (J × J) S)
    (hR : R.map (algebraMap C S) = R')
    (b : Basis (OrderedWord J) C (Reflection.Algebra R))
    (hb : ∀ w, b w = wordProduct (Reflection.generators R) w.val) :
    LinearIndependent S (fun w : OrderedWord J => wordProduct (Reflection.generators R') w.val) := by
  subst R'
  let d := (b.baseChange S).map (Reflection.baseChangeEquiv (S := S) R).toLinearEquiv
  have hd : (fun w => d w) = fun w : OrderedWord J =>
      wordProduct (Reflection.generators (R.map (algebraMap C S))) w.val := by
    funext w
    change Reflection.baseChangeEquiv (S := S) R (b.baseChange S w) = _
    rw [Basis.baseChange_apply, Reflection.baseChangeEquiv_one_tmul, hb, baseChangeMap_wordProduct]
  rw [← hd]
  exact d.linearIndependent

end BaseChange

/-- Independence of the Laurent ordered words implies independence at every
nonzero field parameter, including specializations at roots of unity. -/
theorem standardOrderedWords_linearIndependent_of_laurent (q : Kˣ)
    (h : LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I))) :
    LinearIndependent K (fun w : OrderedWord I =>
      wordProduct (Reflection.generators (standardR (q : K))) w.val) := by
  let : Algebra K[T;T⁻¹] K := (LaurentPolynomial.eval₂ (RingHom.id K) q).toAlgebra
  apply baseChange_orderedWords_linearIndependent (standardLaurentBraid (K := K))
    (standardR (q : K)) (standardLaurentBraid_evaluate q) (laurentOrderedBasisOfIndependent h)
  exact laurentOrderedBasisOfIndependent_apply h

/-- The ordered word basis at a nonzero field parameter, once Laurent word
independence is available. -/
noncomputable def standardOrderedBasisOfLaurent (q : Kˣ)
    (h : LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I))) :
    Basis (OrderedWord I) K (Reflection.Algebra (standardR (ι := I) (q : K))) :=
  Basis.mk (standardOrderedWords_linearIndependent_of_laurent q h) (by
    have hs := standardOrderedWordSpan_eq_top (I := I) (q : K) q.ne_zero
    rw [← hs]
    apply Submodule.span_mono
    intro x hx
    obtain ⟨w, h₁, rfl⟩ := hx
    exact ⟨⟨w, h₁⟩, rfl⟩)

@[simp] theorem standardOrderedBasisOfLaurent_apply (q : Kˣ)
    (h : LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I))) (w : OrderedWord I) :
    standardOrderedBasisOfLaurent q h w =
      wordProduct (Reflection.generators (standardR (q : K))) w.val :=
  Basis.mk_apply _ _ _

section CharZero

variable [CharZero K]

/-- The standard reflection equation algebra has an ordered monomial basis
at every nonzero parameter over a field of characteristic zero. -/
noncomputable def standardOrderedBasis (q : Kˣ) :
    Basis (OrderedWord I) K (Reflection.Algebra (standardR (ι := I) (q : K))) :=
  standardOrderedBasisOfLaurent q laurentOrderedWords_linearIndependent

@[simp] theorem standardOrderedBasis_apply (q : Kˣ) (w : OrderedWord I) :
    standardOrderedBasis q w =
      wordProduct (Reflection.generators (standardR (q : K))) w.val :=
  standardOrderedBasisOfLaurent_apply _ _ _

end CharZero

end QuantumCharacteristicIdentities.StandardPBW
