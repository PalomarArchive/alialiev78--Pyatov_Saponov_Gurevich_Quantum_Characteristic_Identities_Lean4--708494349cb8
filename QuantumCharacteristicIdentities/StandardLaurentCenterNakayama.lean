module

public import QuantumCharacteristicIdentities.StandardLaurentGrading
public import QuantumCharacteristicIdentities.StandardLaurentCentralLifts
import Mathlib.RingTheory.Localization.BaseChange

/-! # From the classical Laurent fiber to the generic center -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial TensorProduct nonZeroDivisors

variable {K : Type*} [Field K] {n : ℕ}

local notation "ℒ" => K[T;T⁻¹]
local notation "𝒜" => StandardLaurentReflection K (Fin (n + 1))
local notation "R" => (standardLaurentBraid (K := K) (I := Fin (n + 1)))
local notation "F" => StandardGenericField K
local notation "𝒢" => Reflection.Algebra
  (standardR (ι := Fin (n + 1)) (standardGenericParameter K : F))
local notation "π" => (laurentParameterDifference (1 : Kˣ))

/-- Specialization at one kills exactly the elements divisible by the parameter difference. -/
theorem standardLaurentSpecialize_one_eq_zero_iff (x : 𝒜) :
    standardLaurentSpecialize (1 : Kˣ) x = 0 ↔ ∃ y : 𝒜, x = π • y := by
  rw [← RingHom.mem_ker, standardLaurentSpecialize_ker]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
    refine ⟨y, ?_⟩
    change x = algebraMap ℒ 𝒜 π * y
    rw [Algebra.commutes, hy]
  · rintro ⟨y, rfl⟩
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨y, (Algebra.commutes π y).symm⟩

/-- Taking a bounded-degree cutoff preserves equality after classical specialization. -/
theorem standardLaurentDegreeCutoff_specialize_congr (d : ℕ) {x y : 𝒜}
    (h : standardLaurentSpecialize (1 : Kˣ) x = standardLaurentSpecialize (1 : Kˣ) y) :
    standardLaurentSpecialize (1 : Kˣ) (reflectionDegreeCutoff R d x) =
      standardLaurentSpecialize (1 : Kˣ) (reflectionDegreeCutoff R d y) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  obtain ⟨z, hz⟩ := (standardLaurentSpecialize_one_eq_zero_iff (x - y)).mp
    (by rw [map_sub, h, sub_self])
  rw [hz, map_smul]
  exact (standardLaurentSpecialize_one_eq_zero_iff _).mpr ⟨_, rfl⟩

private theorem parameterIdeal_ne_top : Ideal.span {π} ≠ (⊤ : Ideal ℒ) := by
  rw [ne_eq, Ideal.span_singleton_eq_top]
  intro h
  have he := h.map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ))
  rw [laurentParameterDifference_eval] at he
  exact not_isUnit_zero he

/-- The generic scalar extension, as a semilinear map. -/
noncomputable def standardLaurentGenericSemilinear : 𝒜 →ₛₗ[algebraMap ℒ F] 𝒢 where
  toFun := standardLaurentGenericMap
  map_add' := map_add _
  map_smul' r x := by
    change standardLaurentGenericMap (algebraMap ℒ 𝒜 r * x) =
      algebraMap F 𝒢 (algebraMap ℒ F r) * standardLaurentGenericMap x
    rw [map_mul, standardLaurentGenericMap_scalar, standardGeneric_eval]

/-- Covering the bounded central fiber by a submodule promotes its spanning
property to the generic Laurent parameter. -/
theorem standardLaurent_boundedCenter_generic_span_eq
    (d : ℕ) (S : Submodule ℒ 𝒜)
    (hreg : Function.Injective (fun x : 𝒜 => π • x))
    (hS : S ≤ centerInSubmodule (reflectionBoundedWords R d))
    (hcover : ∀ z ∈ centerInSubmodule (reflectionBoundedWords R d),
      ∃ s ∈ S, standardLaurentSpecialize (1 : Kˣ) z = standardLaurentSpecialize (1 : Kˣ) s) :
    Submodule.span F (standardLaurentGenericMap '' (centerInSubmodule (reflectionBoundedWords R d) : Set 𝒜)) =
      Submodule.span F (standardLaurentGenericMap '' (S : Set 𝒜)) :=
  finiteCenter_span_image_eq_of_specialization standardLaurentGenericSemilinear
    (IsFractionRing.injective ℒ F) π parameterIdeal_ne_top (reflectionBoundedWords R d) S hreg
    (laurentReflectionBoundedWords_saturated π hreg d) (standardLaurentSpecialize (1 : Kˣ))
    (fun _ => standardLaurentSpecialize_one_eq_zero_iff _ |>.mp)
    (laurentReflection_center_boundedWords_fg d) hS hcover

/-- Every generic element can be written with a common Laurent denominator. -/
theorem standardLaurentGeneric_exists_denominator (x : 𝒢) :
    ∃ r : ℒ, r ≠ 0 ∧ ∃ y : 𝒜, algebraMap ℒ F r • x = standardLaurentGenericMap y := by
  let e : F ⊗[ℒ] 𝒜 ≃ₐ[F] 𝒢 :=
    (Reflection.baseChangeEquiv (S := F) R).trans (Reflection.braidCongr standardLaurentBraid_map_generic)
  have he (y : 𝒜) : e ((1 : F) ⊗ₜ[ℒ] y) = standardLaurentGenericMap y := by
    dsimp only [e, AlgEquiv.trans_apply]
    rw [Reflection.baseChangeEquiv_one_tmul]
    rfl
  obtain ⟨⟨y, r⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℒ)
    (TensorProduct.mk ℒ F 𝒜 1) (e.symm x)
  refine ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp r.2, y, ?_⟩
  have hh := congrArg e h
  change e ((r : ℒ) • (e.symm x)) = e ((1 : F) ⊗ₜ[ℒ] y) at hh
  rw [← IsScalarTower.algebraMap_smul F, map_smul, AlgEquiv.apply_symm_apply, he] at hh
  exact hh

/-- A central generic element admits a Laurent numerator that is itself central
whenever the Laurent coefficient module is flat. -/
theorem standardLaurentGeneric_center_exists_denominator [Module.Flat ℒ 𝒜]
    (x : 𝒢) (hx : x ∈ Subalgebra.center F 𝒢) :
    ∃ r : ℒ, r ≠ 0 ∧ ∃ y ∈ Subalgebra.center ℒ 𝒜,
      algebraMap ℒ F r • x = standardLaurentGenericMap y := by
  obtain ⟨r, hr, y, hy⟩ := standardLaurentGeneric_exists_denominator x
  refine ⟨r, hr, y, ?_, hy⟩
  apply Subalgebra.mem_center_iff.mpr
  intro a
  apply standardLaurentGenericMap_injective_of_flat (K := K) (n := n)
  rw [map_mul, map_mul, ← hy, mul_smul_comm, smul_mul_assoc, Subalgebra.mem_center_iff.mp hx]

/-- To span the generic center it is enough to cover the classical images
of its bounded Laurent central lifts, degree by degree. -/
theorem standardLaurentGeneric_center_mem_span_of_bounded_cover [Module.Flat ℒ 𝒜]
    (S : Submodule ℒ 𝒜) (hreg : Function.Injective (fun x : 𝒜 => π • x))
    (hcover : ∀ d, ∀ z ∈ centerInSubmodule (reflectionBoundedWords R d),
      ∃ s ∈ S ⊓ centerInSubmodule (reflectionBoundedWords R d),
        standardLaurentSpecialize (1 : Kˣ) z = standardLaurentSpecialize (1 : Kˣ) s)
    (x : 𝒢) (hx : x ∈ Subalgebra.center F 𝒢) :
    x ∈ Submodule.span F (standardLaurentGenericMap '' (S : Set 𝒜)) := by
  obtain ⟨r, hr, y, hy, hry⟩ := standardLaurentGeneric_center_exists_denominator x hx
  obtain ⟨d, hd⟩ := laurentReflection_exists_boundedWords y
  let Z := centerInSubmodule (reflectionBoundedWords R d)
  have hy' : standardLaurentGenericMap y ∈
      Submodule.span F (standardLaurentGenericMap '' (Z : Set 𝒜)) :=
    Submodule.subset_span ⟨y, ⟨hd, hy⟩, rfl⟩
  rw [standardLaurent_boundedCenter_generic_span_eq d (S ⊓ Z) hreg inf_le_right (hcover d),
    ← hry] at hy'
  have hr' : (algebraMap ℒ F) r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ℒ F)).2 hr
  apply (Submodule.span_mono (Set.image_mono (show S ⊓ Z ≤ S from inf_le_left)))
  simpa only [inv_smul_smul₀ hr'] using
    (Submodule.span F (standardLaurentGenericMap '' ((S ⊓ Z : Submodule ℒ 𝒜) : Set 𝒜))).smul_mem
      ((algebraMap ℒ F r)⁻¹) hy'

end QuantumCharacteristicIdentities
