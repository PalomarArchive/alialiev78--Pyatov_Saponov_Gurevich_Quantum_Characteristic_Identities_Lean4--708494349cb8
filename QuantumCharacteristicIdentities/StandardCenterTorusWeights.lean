module

public import QuantumCharacteristicIdentities.StandardCenterTorus
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # The weight restriction on central elements

Words have weights under diagonal conjugation. If the first diagonal
entry cancels, independence of distinct eigenspaces forces its torus-fixed
elements to be spanned by words balanced at the first coordinate. -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardCenterTorus

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

/-- A word evaluated on the entries of the universal matrix. -/
def generatorWord (q : K) (w : List (I × I)) :
    Reflection.Algebra (standardR (ι := I) q) :=
  (w.map fun p => Reflection.generators (standardR q) p.1 p.2).prod

omit [Fintype I] in
/-- The number of occurrences in column `m` minus those in row `m`. -/
def anchorDegree (m : I) (w : List (I × I)) : ℤ :=
  (w.map fun p => (if p.2 = m then 1 else 0) - (if p.1 = m then 1 else 0)).sum

omit [Fintype I] in
private theorem anchorWeights_scalar (m : I) (q : Kˣ) (p : I × I) :
    (↑(anchorWeights m q p.1) : K) * (↑((anchorWeights m q p.2)⁻¹) : K) =
      (q : K) ^ (2 * anchorDegree m [p]) := by
  by_cases hi : p.1 = m <;> by_cases hj : p.2 = m <;>
    simp [anchorWeights, anchorDegree, hi, hj, inv_pow, zpow_neg]

/-- A word is a weight vector for the distinguished conjugation. -/
theorem torusHom_generatorWord (m : I) (q : Kˣ) (w : List (I × I)) :
    torusHom (anchorWeights m q) (q : K) (generatorWord (q : K) w) =
      (q : K) ^ (2 * anchorDegree m w) • generatorWord (q : K) w := by
  induction w with
  | nil => simp [generatorWord, anchorDegree]
  | cons p w ih =>
    change torusHom _ _ (Reflection.generators _ p.1 p.2 * generatorWord (q : K) w) =
      _ • (Reflection.generators _ p.1 p.2 * generatorWord (q : K) w)
    rw [map_mul, torusHom_generators, anchorWeights_scalar, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← zpow_add₀ q.ne_zero]
    rw [show anchorDegree m (p :: w) = anchorDegree m [p] + anchorDegree m w by
      simp [anchorDegree], mul_add]

private theorem adjoin_generators (q : K) :
    Algebra.adjoin K (Set.range fun p : I × I =>
      Reflection.generators (standardR q) p.1 p.2) = ⊤ := by
  let R := standardR (ι := I) q
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨w, rfl⟩ : ∃ w, Reflection.quotientHom R w = z :=
    (Reflection.congruence R).mkₐ_surjective z
  induction w using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
  | grade1 p =>
    exact Algebra.subset_adjoin ⟨p, rfl⟩
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

private theorem word_of_closure (q : K) (z : Reflection.Algebra (standardR (ι := I) q))
    (hz : z ∈ Submonoid.closure (Set.range fun p : I × I => Reflection.generators (standardR q) p.1 p.2)) :
    ∃ w, generatorWord q w = z := by
  obtain ⟨xs, hxs, rfl⟩ := Submonoid.exists_list_of_mem_closure hz
  clear hz
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨p, hp⟩ := hxs x List.mem_cons_self
    obtain ⟨w, hw⟩ := ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
    change Reflection.generators (standardR q) p.1 p.2 = x at hp
    exact ⟨p :: w, by simp only [generatorWord, List.map_cons, List.prod_cons] at hw ⊢
                      rw [hp, hw]⟩

/-- The submodule spanned by words of a specified weight at the first coordinate. -/
def anchorWordSpan (m : I) (q : K) (d : ℤ) :
    Submodule K (Reflection.Algebra (standardR (ι := I) q)) :=
  Submodule.span K { z | ∃ w, anchorDegree m w = d ∧ generatorWord q w = z }

private theorem iSup_anchorWordSpan (m : I) (q : K) : ⨆ d, anchorWordSpan m q d = ⊤ := by
  apply top_unique
  change (⊤ : Subalgebra K (Reflection.Algebra (standardR (ι := I) q))).toSubmodule ≤ _
  rw [← adjoin_generators (I := I) q, Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨w, rfl⟩ := word_of_closure q z hz
  exact Submodule.mem_iSup_of_mem (anchorDegree m w) (Submodule.subset_span ⟨w, rfl, rfl⟩)

private theorem anchorWordSpan_le_eigenspace (m : I) (q : Kˣ) (d : ℤ) :
    anchorWordSpan m (q : K) d ≤
      Module.End.eigenspace (torusHom (anchorWeights m q) (q : K)).toLinearMap
        ((q : K) ^ (2 * d)) := by
  apply Submodule.span_le.mpr
  rintro z ⟨w, hw, rfl⟩
  apply (Module.End.mem_eigenspace_iff).mpr
  exact hw ▸ torusHom_generatorWord m q w

private theorem anchorRoot_eq_one (q : Kˣ) (hq : orderOf q = 0) (d : ℤ)
    (h : (q : K) ^ (2 * d) = 1) : d = 0 := by
  have hu : q ^ (2 * d) = 1 := by
    apply Units.ext
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_one] using h
  have hd := orderOf_dvd_iff_zpow_eq_one.mpr hu
  simp only [hq, Nat.cast_zero, zero_dvd_iff] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by decide)

/-- For an infinite-order parameter, a fixed vector is a linear combination
of words balanced at the distinguished coordinate. -/
theorem fixed_mem_anchorWordSpan_zero (m : I) (q : Kˣ) (hq : orderOf q = 0)
    {z : Reflection.Algebra (standardR (ι := I) (q : K))}
    (hz : torusHom (anchorWeights m q) (q : K) z = z) :
    z ∈ anchorWordSpan m (q : K) 0 := by
  let W := anchorWordSpan m (q : K)
  let T := ⨆ (d : ℤ) (_ : d ≠ 0), W d
  let f : Module.End K (Reflection.Algebra (standardR (ι := I) (q : K))) := (torusHom (anchorWeights m q) (q : K)).toLinearMap
  have ht : (⨆ d, W d) ≤ W 0 ⊔ T := by
    apply iSup_le
    intro d
    by_cases hd : d = 0
    · subst d
      exact le_sup_left
    · exact (le_iSup_of_le d (le_iSup (fun _ : d ≠ 0 => W d) hd)).trans le_sup_right
  have htop : (⊤ : Submodule K _) ≤ W 0 ⊔ T := by
    rwa [iSup_anchorWordSpan m (q : K)] at ht
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop (Submodule.mem_top : z ∈ ⊤))
  have hz' : z ∈ f.eigenspace 1 := (Module.End.mem_eigenspace_iff).mpr (by simpa [f] using hz)
  have ha' : a ∈ f.eigenspace 1 := by
    simpa only [mul_zero, zpow_zero] using anchorWordSpan_le_eigenspace m q 0 ha
  have hb' : b ∈ f.eigenspace 1 := by
    simpa only [← hab, add_sub_cancel_left] using (f.eigenspace 1).sub_mem hz' ha'
  have hd : Disjoint (f.eigenspace 1) T := by
    refine Disjoint.mono_right ?_ (f.eigenspaces_iSupIndep 1)
    refine iSup_le fun d => iSup_le fun hne => ?_
    refine (anchorWordSpan_le_eigenspace m q d).trans ?_
    exact le_iSup_of_le _ (le_iSup (fun _ : _ ≠ 1 => f.eigenspace _) (fun h => hne (anchorRoot_eq_one q hq d h)))
  have hb0 : b = 0 := Submodule.disjoint_def.mp hd b hb' hb
  simpa [← hab, hb0] using ha

/-- With cancellation at the first diagonal entry, central elements
are supported on degree-zero words for its coordinate. -/
theorem center_mem_anchorWordSpan_zero (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    (hq : orderOf q = 0) (hreg : Function.Injective (· * firstDiagonal m (q : K)))
    {z : Reflection.Algebra (standardR (ι := I) (q : K))} (hz : z ∈ Subalgebra.center K _) :
    z ∈ anchorWordSpan m (q : K) 0 :=
  fixed_mem_anchorWordSpan_zero m q hq (center_fixed_of_firstDiagonal_cancel m hm q hreg hz)

end QuantumCharacteristicIdentities.StandardCenterTorus
