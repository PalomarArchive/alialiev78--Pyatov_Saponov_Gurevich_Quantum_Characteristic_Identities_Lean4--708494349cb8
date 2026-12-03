module

public import QuantumCharacteristicIdentities.StandardMonodromyClassical
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Classical tensor actions with inert sites -/

@[expose] public section

namespace QuantumCharacteristicIdentities.ClassicalMonodromy

open scoped BigOperators Kronecker

variable {K I J L : Type*} [CommRing K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- Separate the sites in the image of `e` from the inactive sites. -/
noncomputable def splitSites (e : J ↪ L) :
    (L → I) ≃ (J → I) × ({j : L // j ∉ Set.range e} → I) := by
  classical
  let u : J ⊕ {j : L // j ∉ Set.range e} ≃ L :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range e))
  exact (Equiv.arrowCongr u.symm (Equiv.refl I)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Insert identities on all sites outside the image of `e`. -/
noncomputable def padSites (e : J ↪ L) :
    Matrix (J → I) (J → I) K →+* Matrix (L → I) (L → I) K := by
  classical
  refine (Matrix.reindexRingEquiv K (splitSites (I := I) e).symm).toRingHom.comp ?_
  let O := {j : L // j ∉ Set.range e} → I
  refine
    { toFun := fun M => M ⊗ₖ (1 : Matrix O O K)
      map_one' := Matrix.one_kronecker_one
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_ }
  · intro M N
    rw [← Matrix.mul_kronecker_mul, mul_one]
  · exact Matrix.zero_kronecker 1
  · intro M N
    exact Matrix.add_kronecker M N 1

theorem padSites_apply (e : J ↪ L) (M : Matrix (J → I) (J → I) K) (u v : L → I) :
    padSites e M u v = M (u ∘ e) (v ∘ e) *
      (if ∀ j ∉ Set.range e, u j = v j then 1 else 0) := by
  classical
  let O := {j : L // j ∉ Set.range e} → I
  change M (u ∘ e) (v ∘ e) * (1 : Matrix O O K)
    (fun j : {j : L // j ∉ Set.range e} => u j.1) (fun j => v j.1) = _
  rw [Matrix.one_apply]
  have he : (fun j : {j : L // j ∉ Set.range e} => u j.1) = (fun j => v j.1) ↔
    ∀ j ∉ Set.range e, u j = v j :=
    ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h _ j.2⟩
  simp only [he]

theorem padSites_siteUnit (e : J ↪ L) (p : J) (a : I × I) :
    padSites e (siteUnit (K := K) p a) = siteUnit (e p) a := by
  classical
  ext u v
  rw [padSites_apply, siteUnit_apply, siteUnit_apply]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  change (if (u (e p) = a.2 ∧ v (e p) = a.1 ∧ ∀ j ≠ p, u (e j) = v (e j)) ∧
      (∀ j ∉ Set.range e, u j = v j) then 1 else 0) = _
  congr 1
  apply propext
  constructor
  · rintro ⟨⟨hu, hv, h⟩, hout⟩
    refine ⟨hu, hv, fun j hj => ?_⟩
    by_cases hj' : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj'
      exact h i (fun hi => hj (congrArg e hi))
    · exact hout j hj'
  · rintro ⟨hu, hv, h⟩
    refine ⟨⟨hu, hv, fun j hj => h _ (fun he => hj (e.injective he))⟩, fun j hj => h _ ?_⟩
    exact fun he => hj ⟨p, he.symm⟩

theorem padSites_coproductUnit (e : J ↪ L) (a : I × I) :
    padSites e (coproductUnit (K := K) Finset.univ a) = coproductUnit (Finset.univ.map e) a := by
  simp only [coproductUnit, map_sum, Finset.sum_map, padSites_siteUnit]

theorem padSites_list_coproductWord (e : J ↪ L) (w : List (I × I)) :
    padSites e (w.map (coproductUnit (K := K) (Finset.univ : Finset J))).prod =
      (w.map (coproductUnit (K := K) (Finset.univ.map e))).prod := by
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact padSites_coproductUnit e a

theorem padSites_smul (e : J ↪ L) (r : K) (M : Matrix (J → I) (J → I) K) :
    padSites e (r • M) = r • padSites e M := by
  ext u v
  rw [padSites_apply, Matrix.smul_apply, Matrix.smul_apply, padSites_apply, smul_mul_assoc]

section OrderedWords

variable [LinearOrder I] [IsDomain K] [CharZero K]

/-- Full tensor powers already separate the ordered words, because identities
can be inserted at all sites outside an arbitrary active subset. -/
theorem linearIndependent_fullCoproductTests_list :
    LinearIndependent K (fun w : {w : List (I × I) // w.Pairwise (fun a b => toLex a ≤ toLex b)} =>
      fun m : ℕ => (w.1.map (coproductUnit (K := K) (Finset.univ : Finset (Fin m)))).prod) := by
  classical
  rw [linearIndependent_iff']
  intro S c h
  apply linearIndependent_iff'.mp (linearIndependent_coproductTests_list (K := K) (I := I)) S c
  funext m U
  let e : Fin (Fintype.card U) ↪ Fin m := (Fintype.equivFin U).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have he : Finset.univ.map e = U := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ ((Fintype.equivFin U).symm i).2,
      fun hj => ⟨Fintype.equivFin U ⟨j, hj⟩, by simp [e]⟩⟩
  have hs := congrArg (fun f => f (Fintype.card U)) h
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hs ⊢
  have hm := congrArg (padSites (K := K) (I := I) e) hs
  simp only [map_sum, padSites_smul, map_zero, padSites_list_coproductWord, he] at hm
  exact hm

end OrderedWords

end QuantumCharacteristicIdentities.ClassicalMonodromy
