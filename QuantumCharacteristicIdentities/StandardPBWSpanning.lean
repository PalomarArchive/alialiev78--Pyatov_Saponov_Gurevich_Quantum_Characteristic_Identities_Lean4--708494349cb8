module

public import QuantumCharacteristicIdentities.StandardPBWRelations
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Pairwise

/-! # Ordered monomials span the standard reflection equation algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

variable {K I A : Type*} [CommRing K] [LinearOrder I] [Fintype I] [Ring A] [Algebra K A]

/-- The value of a word in a matrix's entries, multiplied from left to right. -/
def wordProduct (L : Matrix I I A) (w : List (I × I)) : A :=
  (w.map fun i => L i.1 i.2).prod

omit [LinearOrder I] [Fintype I] in
private theorem wordProduct_append (L : Matrix I I A) (p s : List (I × I)) :
    wordProduct L (p ++ s) = wordProduct L p * wordProduct L s := by
  simp [wordProduct]

/-- The linear span of ordered monomials of degree `n`. -/
def orderedDegreeSpan (L : Matrix I I A) (n : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ w : List (I × I), w.length = n ∧
    w.Pairwise (fun u v => toLex u ≤ toLex v) ∧ x = wordProduct L w}

omit [Fintype I] in
private theorem ordered_or_descending (w : List (I × I)) :
    w.Pairwise (fun u v => toLex u ≤ toLex v) ∨
      ∃ p s u v, w = p ++ u :: v :: s ∧ toLex v < toLex u := by
  induction w with
  | nil => exact Or.inl List.Pairwise.nil
  | cons u w ih =>
    cases w with
    | nil => exact Or.inl (by simp)
    | cons v s =>
      rcases ih with hs | ⟨p, t, x, y, he, hyx⟩
      · by_cases huv : toLex u ≤ toLex v
        · exact Or.inl (List.isChain_iff_pairwise.mp
            (List.isChain_cons_cons.mpr ⟨huv, List.isChain_iff_pairwise.mpr hs⟩))
        · exact Or.inr ⟨[], s, u, v, rfl, lt_of_not_ge huv⟩
      · exact Or.inr ⟨u :: p, t, x, y, congrArg (u :: ·) he, hyx⟩

private def wordLess {n : ℕ} (u v : List.Vector (I × I) n) : Prop :=
  List.Lex (fun i j => toLex i < toLex j) u.val v.val

private theorem wordLess_wf (n : ℕ) :
    WellFounded (wordLess (I := I) (n := n)) := by
  have : Std.Irrefl (fun i j : I × I => toLex i < toLex j) := ⟨fun _ => lt_irrefl _⟩
  have : IsTrans (List.Vector (I × I) n) wordLess :=
    ⟨fun _ _ _ h₁ h₂ => List.lex_trans (fun h h' => lt_trans h h') h₁ h₂⟩
  have : Std.Irrefl (wordLess (I := I) (n := n)) :=
    ⟨fun v h => @irrefl _ (List.Lex (fun i j => toLex i < toLex j)) _ v.val h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Straightening preserves word length: every monomial lies in its ordered degree span. -/
theorem unit_wordProduct_mem_orderedDegreeSpan (q : Kˣ)
    (L : Matrix I I A) (hL : Reflection.Satisfies (unitBraid q) L) (w : List (I × I)) :
    wordProduct L w ∈ orderedDegreeSpan (K := K) L w.length := by
  let n := w.length
  let motive (z : List.Vector (I × I) n) := wordProduct L z.val ∈ orderedDegreeSpan (K := K) L n
  change motive ⟨w, rfl⟩
  apply (wordLess_wf (I := I) n).induction (C := motive)
  intro z ih
  obtain ⟨z, hz⟩ := z
  rcases ordered_or_descending z with hsorted | ⟨p, s, u, v, rfl, hvu⟩
  · exact Submodule.subset_span ⟨z, hz, hsorted, rfl⟩
  · let f : A →ₗ[K] A :=
      (LinearMap.mulRight K (wordProduct L s)).comp (LinearMap.mulLeft K (wordProduct L p))
    have hf (x y : I × I) :
        f (L x.1 x.2 * L y.1 y.2) = wordProduct L (p ++ x :: y :: s) := by
      simp only [f, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        wordProduct_append]
      simp [wordProduct, mul_assoc]
    have hsmaller (x y : I × I) (hx : toLex x < toLex u) :
        wordProduct L (p ++ x :: y :: s) ∈ orderedDegreeSpan (K := K) L n := by
      have hn : (p ++ x :: y :: s).length = n := by simpa using hz
      exact ih ⟨p ++ x :: y :: s, hn⟩
        (List.Lex.append_left _ (List.Lex.rel hx) p)
    have hs : earlierProducts (K := K) L u ≤ (orderedDegreeSpan (K := K) L n).comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      rw [hf]
      exact hsmaller x y hx
    have h := hs (unit_product_mem_earlierProducts q L hL hvu)
    rw [Submodule.mem_comap] at h
    rw [hf] at h
    exact h

omit [LinearOrder I] [Fintype I] in
private theorem wordProducts_closure_subset (L : Matrix I I A) :
    (Submonoid.closure (Set.range (fun i : I × I => L i.1 i.2)) : Set A) ⊆
      Set.range (wordProduct L) := by
  let M : Submonoid A :=
    { carrier := Set.range (wordProduct L)
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨s, rfl⟩
        exact ⟨p ++ s, wordProduct_append L p s⟩ }
  change Submonoid.closure _ ≤ M
  apply Submonoid.closure_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨[i], by simp [wordProduct]⟩

/-- If a solution generates its coefficient algebra, the ordered monomials span that algebra. -/
theorem unit_orderedWordSpan_eq_top_of_adjoin (q : Kˣ)
    (L : Matrix I I A) (hL : Reflection.Satisfies (unitBraid q) L)
    (hgen : Algebra.adjoin K (Set.range (fun i : I × I => L i.1 i.2)) = ⊤) :
    Submodule.span K {x | ∃ w : List (I × I),
      w.Pairwise (fun u v => toLex u ≤ toLex v) ∧ x = wordProduct L w} = ⊤ := by
  apply top_unique
  change (⊤ : Subalgebra K A).toSubmodule ≤ _
  rw [← hgen, Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro x hx
  obtain ⟨w, rfl⟩ := wordProducts_closure_subset L hx
  apply Submodule.span_mono _ (unit_wordProduct_mem_orderedDegreeSpan q L hL w)
  rintro _ ⟨z, _, hsorted, rfl⟩
  exact ⟨z, hsorted, rfl⟩

/-- In the standard universal reflection algebra, row-then-column ordered monomials span. -/
theorem orderedWordSpan_eq_top_of_braid (q : Kˣ)
    (R : Matrix (I × I) (I × I) K) (hR : R = unitBraid q) :
    let L := Reflection.generators R
    Submodule.span K {x | ∃ w : List (I × I),
      w.Pairwise (fun u v => toLex u ≤ toLex v) ∧ x = wordProduct L w} = ⊤ := by
  subst R
  let R := unitBraid (I := I) q
  intro L
  apply unit_orderedWordSpan_eq_top_of_adjoin q L (Reflection.generators_satisfy R)
  let π := Reflection.quotientHom R
  have hgen : (fun i : I × I => L i.1 i.2) = π ∘ FreeAlgebra.ι K := by
    funext i
    rfl
  rw [hgen, Set.range_comp, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι,
    Algebra.map_top, AlgHom.range_eq_top]
  exact (Reflection.congruence R).mkₐ_surjective

section Field

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

/-- Straightening in the field-valued standard reflection equation preserves word length. -/
theorem wordProduct_mem_orderedDegreeSpan {q : F} (hq : q ≠ 0)
    (L : Matrix I I B) (hL : Reflection.Satisfies (standardR q) L) (w : List (I × I)) :
    wordProduct L w ∈ orderedDegreeSpan (K := F) L w.length :=
  unit_wordProduct_mem_orderedDegreeSpan (Units.mk0 q hq) L
    (by rwa [unitBraid_eq_standardR]) w

/-- In the standard field-valued reflection algebra, row-then-column ordered monomials span. -/
theorem standardOrderedWordSpan_eq_top (q : F) (hq : q ≠ 0) :
    let R := standardR (ι := I) q
    let L := Reflection.generators R
    Submodule.span F {x | ∃ w : List (I × I),
      w.Pairwise (fun u v => toLex u ≤ toLex v) ∧ x = wordProduct L w} = ⊤ := by
  exact orderedWordSpan_eq_top_of_braid (Units.mk0 q hq) (standardR q)
    (unitBraid_eq_standardR (Units.mk0 q hq)).symm

end Field

end QuantumCharacteristicIdentities.StandardPBW
