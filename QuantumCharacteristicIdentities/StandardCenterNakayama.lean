module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Finite center generation from specialization

When a central submodule is saturated with respect to the parameter,
generation of its residue by lifted central elements implies generation after
passing to the rational-function field. Finiteness is used through Nakayama's
lemma, and saturation follows from cancellation of the parameter in the algebra
and saturation of the prescribed degree submodule.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped Pointwise

section Modules

variable {C M : Type*} [CommRing C] [AddCommGroup M] [Module C M]

/-- A saturated finite submodule is spanned, up to a common nonzero denominator,
by any submodule that covers its residue modulo a proper parameter ideal. -/
theorem finiteSubmodule_exists_denominator_of_specialization
    (π : C) (hπ : Ideal.span {π} ≠ (⊤ : Ideal C)) (Z S : Submodule C M) (hZ : Z.FG)
    (hsat : ∀ x : M, π • x ∈ Z → x ∈ Z)
    (hcover : ∀ z ∈ Z, ∃ s ∈ S, ∃ y : M, z = s + π • y)
    (hSZ : S ≤ Z) :
    ∃ r : C, r - 1 ∈ Ideal.span {π} ∧ r ≠ 0 ∧ ∀ z ∈ Z, r • z ∈ S := by
  have hzsup : Z ≤ S ⊔ Ideal.span {π} • Z := by
    intro z hz
    obtain ⟨s, hs, y, he⟩ := hcover z hz
    have hy : y ∈ Z := hsat y (by
      have hsub : z - s ∈ Z := Z.sub_mem hz (hSZ hs)
      rwa [he, add_sub_cancel_left] at hsub)
    exact Submodule.mem_sup.mpr
      ⟨s, hs, π • y, Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton π)) hy, he.symm⟩
  obtain ⟨r, hr, hsmul⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hZ le_rfl hzsup
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_sub] at hr
    exact hπ (Ideal.eq_top_of_isUnit_mem _ hr isUnit_one.neg)
  exact ⟨r, hr, hr0, fun z hz => hsmul (Submodule.smul_mem_pointwise_smul z r Z hz)⟩

variable {F N : Type*} [Field F] [Algebra C F] [AddCommGroup N] [Module F N]

/-- A common nonzero denominator suffices to transfer spanning to a field. -/
theorem submodule_span_image_eq_of_denominator
    (f : M →ₛₗ[algebraMap C F] N) (hf : Function.Injective (algebraMap C F))
    (Z S : Submodule C M) (hSZ : S ≤ Z) (r : C) (hr0 : r ≠ 0)
    (hrZ : ∀ z ∈ Z, r • z ∈ S) :
    Submodule.span F (f '' (Z : Set M)) = Submodule.span F (f '' (S : Set M)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_mono hSZ))
  rintro _ ⟨z, hz, rfl⟩
  change f z ∈ Submodule.span F (f '' (S : Set M))
  have hz' : f (r • z) ∈ Submodule.span F (f '' (S : Set M)) :=
    Submodule.subset_span ⟨r • z, hrZ z hz, rfl⟩
  rw [f.map_smulₛₗ] at hz'
  have hrF : (algebraMap C F) r ≠ 0 := (map_ne_zero_iff _ hf).2 hr0
  simpa only [inv_smul_smul₀ hrF] using
    (Submodule.span F (f '' (S : Set M))).smul_mem ((algebraMap C F r)⁻¹) hz'

/-- After an injective scalar extension to a field, the image of the saturated submodule
is spanned by the images of any family covering its specialization. -/
theorem finiteSubmodule_span_image_eq_of_specialization
    (f : M →ₛₗ[algebraMap C F] N) (hf : Function.Injective (algebraMap C F))
    (π : C) (hπ : Ideal.span {π} ≠ (⊤ : Ideal C)) (Z S : Submodule C M) (hZ : Z.FG)
    (hsat : ∀ x : M, π • x ∈ Z → x ∈ Z)
    (hcover : ∀ z ∈ Z, ∃ s ∈ S, ∃ y : M, z = s + π • y)
    (hSZ : S ≤ Z) :
    Submodule.span F (f '' (Z : Set M)) = Submodule.span F (f '' (S : Set M)) := by
  obtain ⟨r, _, hr0, hrZ⟩ :=
    finiteSubmodule_exists_denominator_of_specialization π hπ Z S hZ hsat hcover hSZ
  exact submodule_span_image_eq_of_denominator f hf Z S hSZ r hr0 hrZ

end Modules

section Algebras

variable {C A B : Type*} [CommRing C] [Ring A] [Algebra C A] [Ring B]

/-- A regular scalar cannot turn a noncentral element into a central one. -/
theorem center_mem_of_regular_smul
    (π : C) (hreg : Function.Injective (fun x : A => π • x))
    {x : A} (hx : π • x ∈ Subalgebra.center C A) :
    x ∈ Subalgebra.center C A := by
  rw [Subalgebra.mem_center_iff] at hx ⊢
  intro y
  apply hreg
  simpa only [mul_smul_comm, smul_mul_assoc] using hx y

/-- The central elements lying in a prescribed submodule. -/
def centerInSubmodule (H : Submodule C A) : Submodule C A :=
  H ⊓ (Subalgebra.center C A).toSubmodule

/-- A finite piece of the center specializes to a generating family up to a common
denominator, provided the ambient bounded-degree submodule is parameter-saturated. -/
theorem finiteCenter_exists_denominator_of_specialization
    (π : C) (hπ : Ideal.span {π} ≠ (⊤ : Ideal C)) (H S : Submodule C A)
    (hreg : Function.Injective (fun x : A => π • x))
    (hsat : ∀ x : A, π • x ∈ H → x ∈ H)
    (spec : A →+* B) (hker : ∀ x : A, spec x = 0 → ∃ y : A, x = π • y)
    (hZ : (centerInSubmodule H).FG)
    (hs : S ≤ centerInSubmodule H)
    (hcover : ∀ z ∈ centerInSubmodule H, ∃ s ∈ S, spec z = spec s) :
    ∃ r : C, r - 1 ∈ Ideal.span {π} ∧ r ≠ 0 ∧ ∀ z ∈ centerInSubmodule H, r • z ∈ S := by
  apply finiteSubmodule_exists_denominator_of_specialization π hπ (centerInSubmodule H) S hZ _ _ hs
  · intro x hx
    exact ⟨hsat x hx.1, center_mem_of_regular_smul π hreg hx.2⟩
  · intro z hz
    obtain ⟨s, hs', he⟩ := hcover z hz
    obtain ⟨y, hy⟩ := hker (z - s) (by rw [map_sub, he, sub_self])
    exact ⟨s, hs', y, by rw [← hy, add_comm s, sub_add_cancel]⟩

/-- After extension to the field, a finite saturated part of the center is
spanned by the generic images of its residue generators. -/
theorem finiteCenter_span_image_eq_of_specialization
    {F N : Type*} [Field F] [Algebra C F] [AddCommGroup N] [Module F N]
    (f : A →ₛₗ[algebraMap C F] N) (hf : Function.Injective (algebraMap C F))
    (π : C) (hπ : Ideal.span {π} ≠ (⊤ : Ideal C)) (H S : Submodule C A)
    (hreg : Function.Injective (fun x : A => π • x))
    (hsat : ∀ x : A, π • x ∈ H → x ∈ H)
    (spec : A →+* B) (hker : ∀ x : A, spec x = 0 → ∃ y : A, x = π • y)
    (hZ : (centerInSubmodule H).FG)
    (hs : S ≤ centerInSubmodule H)
    (hcover : ∀ z ∈ centerInSubmodule H, ∃ s ∈ S, spec z = spec s) :
    Submodule.span F (f '' (centerInSubmodule H : Set A)) =
      Submodule.span F (f '' (S : Set A)) := by
  obtain ⟨r, _, hr0, hr⟩ :=
    finiteCenter_exists_denominator_of_specialization π hπ H S hreg hsat spec hker hZ hs hcover
  exact submodule_span_image_eq_of_denominator f hf _ S hs r hr0 hr

end Algebras

end QuantumCharacteristicIdentities
