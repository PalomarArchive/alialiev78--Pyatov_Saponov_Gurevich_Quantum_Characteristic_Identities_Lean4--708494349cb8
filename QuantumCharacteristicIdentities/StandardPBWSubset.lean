module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.Module.BigOperators

/-! # Inclusion-exclusion over the active tensor sites -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped BigOperators

variable {α β : Type*}

/-- The alternating sum over subsets of `s` containing `t` vanishes unless
`t` already equals `s`. The sign counts the omitted sites. -/
theorem sum_subset_cover_indicator [DecidableEq β] (s t : Finset β) (ht : t ⊆ s) :
    (∑ u ∈ s.powerset, if t ⊆ u then (-1 : ℤ) ^ (s.card - u.card) else 0) =
      if t = s then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hb : (∑ u ∈ s.powerset.filter (t ⊆ ·), (-1 : ℤ) ^ (s.card - u.card)) =
      ∑ v ∈ (s \ t).powerset, (-1 : ℤ) ^ v.card := by
    refine Finset.sum_bij' (fun u _ => s \ u) (fun v _ => s \ v) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have htu := (Finset.mem_filter.mp hu).2
      apply Finset.mem_powerset.mpr
      intro a ha
      obtain ⟨has, hau⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨has, fun hat => hau (htu hat)⟩
    · intro v hv
      have hv' := Finset.mem_powerset.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
      intro a ha
      exact Finset.mem_sdiff.mpr ⟨ht ha, fun hav => (Finset.mem_sdiff.mp (hv' hav)).2 ha⟩
    · intro u hu
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)
    · intro v hv
      exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hv).trans Finset.sdiff_subset)
    · intro u hu
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)]
  rw [hb, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact propext ⟨fun h => Finset.Subset.antisymm ht h, fun h => h ▸ Finset.Subset.rfl⟩

/-- Inclusion-exclusion isolates the assignments using every site. -/
theorem sum_subset_surjective_indicator [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) [Decidable (Function.Surjective f)] :
    (∑ s ∈ (Finset.univ : Finset β).powerset,
        if Finset.univ.image f ⊆ s then (-1 : ℤ) ^ (Fintype.card β - s.card) else 0) =
      if Function.Surjective f then 1 else 0 := by
  have he : Finset.univ.image f = Finset.univ ↔ Function.Surjective f :=
    ⟨fun h y => by
      have hy : y ∈ Finset.univ.image f := h ▸ Finset.mem_univ y
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx⟩,
      Finset.image_univ_of_surjective⟩
  simpa only [Finset.card_univ, he] using
    sum_subset_cover_indicator Finset.univ (Finset.univ.image f) (Finset.subset_univ _)

/-- The same selector with values in an arbitrary ring. -/
theorem sum_subset_surjective_indicator_ring {R : Type*} [Ring R]
    [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) [Decidable (Function.Surjective f)] :
    (∑ s ∈ (Finset.univ : Finset β).powerset,
        if Finset.univ.image f ⊆ s then (-1 : R) ^ (Fintype.card β - s.card) else 0) =
      if Function.Surjective f then 1 else 0 := by
  simpa only [map_sum, apply_ite, map_pow, map_neg, map_one, map_zero] using
    congrArg (Int.castRingHom R) (sum_subset_surjective_indicator f)

/-- In a weighted sum of assignments, inclusion-exclusion discards exactly
the assignments that miss at least one site. -/
theorem sum_subset_smul_assignments {R M : Type*} [Ring R] [AddCommMonoid M] [Module R M]
    [Fintype α] [Fintype β] [DecidableEq β] (F : Finset (α → β)) (w : (α → β) → M) :
    (∑ s ∈ (Finset.univ : Finset β).powerset, ((-1 : R) ^ (Fintype.card β - s.card)) •
        (∑ f ∈ F, if Finset.univ.image f ⊆ s then w f else 0)) =
      ∑ f ∈ F, if Function.Surjective f then w f else 0 := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  calc
    _ = (∑ s ∈ (Finset.univ : Finset β).powerset,
        if Finset.univ.image f ⊆ s then (-1 : R) ^ (Fintype.card β - s.card) else 0) • w f := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : Finset.univ.image f ⊆ s <;> simp [hs]
    _ = _ := by
      rw [sum_subset_surjective_indicator_ring]
      by_cases hf : Function.Surjective f <;> simp [hf]

end QuantumCharacteristicIdentities.StandardPBW
