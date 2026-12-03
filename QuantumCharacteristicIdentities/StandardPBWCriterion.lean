module

public import QuantumCharacteristicIdentities.StandardPBWLaurent
public import QuantumCharacteristicIdentities.StandardLaurentFiber
public import QuantumCharacteristicIdentities.ClassicalReflection
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.Sort
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # The Laurent PBW basis criterion at the classical fiber -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped LaurentPolynomial Polynomial
open Module

variable {K I : Type*} [Field K] [LinearOrder I] [Fintype I]

/-- Matrix-entry words ordered first by row, then by column. -/
def OrderedWord (I : Type*) [LinearOrder I] :=
  {w : List (I × I) // w.Pairwise (fun a b => toLex a ≤ toLex b)}

omit [Fintype I] in
private theorem word_exponents_injective :
    Function.Injective (fun w : OrderedWord I => (w.val : Multiset (I × I)).toFinsupp) := by
  intro a b he
  apply Subtype.ext
  have hp : a.val.Perm b.val := Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective he)
  exact List.Perm.eq_of_pairwise (le := fun x y => toLex x ≤ toLex y)
    (fun _ _ _ _ h₁ h₂ => toLex.injective (le_antisymm h₁ h₂)) a.prop b.prop hp

private theorem classical_word_monomial (w : List (I × I)) :
    classicalCoordinateHom (K := K)
        (wordProduct (Reflection.generators (standardR (ι := I) (1 : K))) w) =
      MvPolynomial.monomial ((w : Multiset (I × I)).toFinsupp) (1 : K) := by
  induction w with
  | nil => simp [wordProduct]
  | cons a w ih =>
    change classicalCoordinateHom _ = _
    rw [show wordProduct (Reflection.generators (standardR (ι := I) (1 : K))) (a :: w) =
      Reflection.generators (standardR (1 : K)) a.1 a.2 *
        wordProduct (Reflection.generators (standardR (1 : K))) w from rfl]
    rw [map_mul, classicalCoordinateHom_generators, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [one_mul, show ((a :: w : List (I × I)) : Multiset (I × I)) =
      {a} + (w : Multiset (I × I)) from (Multiset.singleton_add a w).symm,
      Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

/-- Ordered words in the classical fiber are linearly independent. -/
theorem classicalOrderedWords_linearIndependent :
    LinearIndependent K (fun w : OrderedWord I =>
      wordProduct (Reflection.generators (standardR (1 : K))) w.val) := by
  apply LinearIndependent.of_comp (classicalCoordinateHom (K := K)).toLinearMap
  change LinearIndependent K (fun w : OrderedWord I => classicalCoordinateHom (K := K)
    (wordProduct (Reflection.generators (standardR (1 : K))) w.val))
  simp_rw [classical_word_monomial]
  simpa only [MvPolynomial.coe_basisMonomials, Function.comp_def] using
    (MvPolynomial.basisMonomials (I × I) K).linearIndependent.comp _
      (word_exponents_injective (I := I))

/-- The ordered word family in the universal Laurent reflection algebra. -/
noncomputable def laurentOrderedWords (w : OrderedWord I) : StandardLaurentReflection K I :=
  wordProduct (Reflection.generators (standardLaurentBraid (K := K))) w.val

private theorem specialize_word (q : Kˣ) (w : List (I × I)) :
    standardLaurentSpecialize q
        (wordProduct (Reflection.generators (standardLaurentBraid (K := K))) w) =
      wordProduct (Reflection.generators (standardR (q : K))) w := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    change standardLaurentSpecialize q (_ * wordProduct _ w) = _ * wordProduct _ w
    rw [map_mul, standardLaurentSpecialize_generators, ih]

private theorem sum_eval_eq_zero (s : Finset (OrderedWord I)) (g : OrderedWord I → K[T;T⁻¹])
    (hg : ∑ i ∈ s, g i • laurentOrderedWords (K := K) i = 0) :
    ∀ i ∈ s, LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (g i) = 0 := by
  apply linearIndependent_iff'.mp (classicalOrderedWords_linearIndependent (K := K)) s
  have hh := congrArg (standardLaurentSpecialize (I := I) (1 : Kˣ)) hg
  rw [map_sum, map_zero] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro j _
  change algebraMap K _ (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (g j)) *
      wordProduct (Reflection.generators (standardR (1 : K))) j.val =
    standardLaurentSpecialize (1 : Kˣ)
      (algebraMap K[T;T⁻¹] _ (g j) * laurentOrderedWords (K := K) j)
  rw [map_mul, standardLaurentSpecialize_scalar, laurentOrderedWords, specialize_word]
  rfl

private theorem difference_ne_zero : laurentParameterDifference (1 : Kˣ) ≠ 0 := by
  intro h
  have e : LaurentPolynomial.T 1 = LaurentPolynomial.C (1 : K) := sub_eq_zero.mp h
  have hd := congrArg LaurentPolynomial.degree e
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_C one_ne_zero] at hd
  norm_num at hd

private theorem difference_not_isUnit : ¬IsUnit (laurentParameterDifference (1 : Kˣ)) := by
  intro h
  have hx := h.map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ))
  rw [laurentParameterDifference_eval] at hx
  exact not_isUnit_zero hx

/-- Absence of `(T - 1)`-torsion lifts linear independence from the classical fiber. -/
theorem laurentOrderedWords_linearIndependent_of_regular
    (hreg : ∀ x : StandardLaurentReflection K I,
      laurentParameterDifference (1 : Kˣ) • x = 0 → x = 0) :
    LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I)) := by
  classical
  have : IsNoetherianRing K[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : K[X]))
      K[T;T⁻¹] inferInstance
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hgi
  let d := laurentParameterDifference (1 : Kˣ)
  obtain ⟨n, z, hdz, hz⟩ := WfDvdMonoid.max_power_factor' hgi (difference_not_isUnit (K := K))
  have reduce (a : OrderedWord I → K[T;T⁻¹])
      (ha : ∑ j ∈ s, a j • laurentOrderedWords (K := K) j = 0) :
      ∃ b : OrderedWord I → K[T;T⁻¹],
        (∑ j ∈ s, b j • laurentOrderedWords (K := K) j = 0) ∧
        ∀ j ∈ s, a j = d * b j := by
    have hv := sum_eval_eq_zero s a ha
    have hd (j : OrderedWord I) (hj : j ∈ s) : d ∣ a j :=
      (laurentParameterDifference_dvd_iff _ _).mpr (hv j hj)
    let b (j : OrderedWord I) := if hj : j ∈ s then Classical.choose (hd j hj) else 0
    have hab (j : OrderedWord I) (hj : j ∈ s) : a j = d * b j := by
      simpa only [b, dite_eq_left hj] using Classical.choose_spec (hd j hj)
    refine ⟨b, hreg _ ?_, hab⟩
    rw [Finset.smul_sum, ← ha]
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_smul, hab j hj]
  have contradictionAtPower (m : ℕ) (a : OrderedWord I → K[T;T⁻¹])
      (ha : ∑ j ∈ s, a j • laurentOrderedWords (K := K) j = 0)
      (ham : a i = d ^ m * z) : False := by
    induction m generalizing a with
    | zero =>
      have hv := sum_eval_eq_zero s a ha i hi
      rw [ham, pow_zero, one_mul] at hv
      exact hdz ((laurentParameterDifference_dvd_iff _ _).mpr hv)
    | succ m ih =>
      obtain ⟨b, hb, hb'⟩ := reduce a ha
      apply ih b hb
      rw [hb' i hi, pow_succ', mul_assoc] at ham
      exact mul_left_cancel₀ difference_ne_zero ham
  exact contradictionAtPower n g he hz

theorem range_laurentOrderedWords :
    (Set.range (laurentOrderedWords (K := K) (I := I))) =
      {x | ∃ w : List (I × I),
        w.Pairwise (fun u v => toLex u ≤ toLex v) ∧
        x = wordProduct (Reflection.generators (standardLaurentBraid (K := K))) w} := by
  ext x
  exact ⟨fun ⟨w, hx⟩ => ⟨w.val, w.prop, hx.symm⟩, fun ⟨w, hs, hx⟩ => ⟨⟨w, hs⟩, hx.symm⟩⟩

/-- The ordered monomial basis over the Laurent ring, under the parameter regularity hypothesis. -/
noncomputable def laurentOrderedBasisOfRegular
    (hreg : ∀ x : StandardLaurentReflection K I,
      laurentParameterDifference (1 : Kˣ) • x = 0 → x = 0) :
    Basis (OrderedWord I) K[T;T⁻¹] (StandardLaurentReflection K I) := by
  apply Basis.mk (laurentOrderedWords_linearIndependent_of_regular hreg)
  rw [range_laurentOrderedWords, laurentOrderedWordSpan_eq_top]

/-- Laurent freeness is equivalent to injectivity of multiplication by the classical parameter difference. -/
theorem laurent_free_iff_no_parameter_torsion :
    Module.Free K[T;T⁻¹] (StandardLaurentReflection K I) ↔
      ∀ x : StandardLaurentReflection K I, laurentParameterDifference (1 : Kˣ) • x = 0 → x = 0 := by
  constructor
  · intro hfree x hx
    let b := Module.Free.chooseBasis K[T;T⁻¹] (StandardLaurentReflection K I)
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    have he : b.repr (laurentParameterDifference (1 : Kˣ) • x) i = b.repr 0 i := congrArg (fun y : StandardLaurentReflection K I => b.repr y i) hx
    simpa [map_smul, difference_ne_zero] using he
  · intro hreg
    exact Module.Free.of_basis (laurentOrderedBasisOfRegular hreg)

end QuantumCharacteristicIdentities.StandardPBW
