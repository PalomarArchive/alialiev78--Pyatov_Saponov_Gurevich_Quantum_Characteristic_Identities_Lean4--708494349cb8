module

public import QuantumCharacteristicIdentities.StandardCenterIndependence
public import QuantumCharacteristicIdentities.StandardPBWFiber
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.List

/-! # The first coefficient above the rank of a terminal block -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardCorner

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- On passage to a terminal block of positive rank, the coefficient of
degree one greater than that rank vanishes. -/
theorem specialize_minor_succ_rank_eq_zero {q : K} (hq : q ≠ 0) (n m : ℕ) (hn : 0 < n)
    (hd : q + q⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + m + 1 → newtonWeight q k ≠ 0) :
    specialize q n (m + 1) (universalStandardMinor q (n + m) (m + 2)) = 0 := by
  let L := Reflection.generators (standardR (ι := Fin (n + m + 1)) q)
  let M := Reflection.generators (standardR (ι := Fin (m + 1)) q)
  let f := specialize q n (m + 1)
  let p := m + 1
  let τ := universalStandardMinor q m
  let s := standardPowerSum1995 q M
  let B := Reflection.Algebra (standardR (ι := Fin (m + 1)) q)
  have hwm (j : ℕ) (h0 : 0 < j) (hj : j ≤ m + 1) : newtonWeight q j ≠ 0 :=
    hw j h0 (by omega)
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    (q ^ (1 - ((m + 1 : ℕ) : ℤ))) • Matrix.diagonal (standardDEntry q)
  have hweight (i : ℕ) : Trace.weighted W (M ^ i) = s i := by
    change Trace.weighted (_ • Matrix.diagonal (standardDEntry q)) (M ^ i) = _
    exact Trace.weighted_scale _ _ _
  have hrec : (∑ i ∈ Finset.range (p + 1), s (1 + i) * ((-1 : B) ^ i * τ (p - i))) = 0 := by
    have hc := standardCayleyHamilton1995 hq m M (Reflection.generators_satisfy _) hd hwm
    have h := trace_recurrence_of_cayleyHamilton M p τ (Trace.weightedAddHom W)
      (Trace.weighted_mul_scalarDiag W) hc 1
    change (∑ i ∈ Finset.range (p + 1), Trace.weighted W (M ^ (1 + i)) *
      ((-1 : B) ^ i * τ (p - i))) = 0 at h
    simpa only [hweight] using h
  have hsum : (∑ i ∈ Finset.range (p + 1), ((-1 : K) ^ (p + 1 - i)) •
      (s (p + 1 - i) * τ i)) = 0 := by
    rw [← Finset.sum_range_reflect]
    have hs : (∑ i ∈ Finset.range (p + 1), ((-1 : K) ^ (p + 1 - (p + 1 - 1 - i))) •
      (s (p + 1 - (p + 1 - 1 - i)) * τ (p + 1 - 1 - i))) =
      -(∑ i ∈ Finset.range (p + 1), s (1 + i) * ((-1 : B) ^ i * τ (p - i))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show p + 1 - 1 - i = p - i by omega, show p + 1 - (p - i) = i + 1 by omega]
      have hsign : (-1 : K) ^ (i + 1) = -((-1 : K) ^ i) := by
        rw [pow_succ', neg_one_mul]
      rw [hsign, Nat.add_comm i 1]
      have hsneg : (-((-1 : K) ^ i)) • (s (1 + i) * τ (p - i)) =
          -(((-1 : K) ^ i) • (s (1 + i) * τ (p - i))) :=
        neg_smul ((-1 : K) ^ i) (s (1 + i) * τ (p - i))
      rw [hsneg]
      apply congrArg Neg.neg
      rw [Algebra.smul_def ((-1 : K) ^ i) (s (1 + i) * τ (p - i)), ← mul_assoc,
        (Algebra.commutes ((-1 : K) ^ i) (s (1 + i))), mul_assoc, map_pow, map_neg, map_one]
    rw [hs, hrec, neg_zero]
  have hN := (quantumNewton_iff_leading_minor _ _ _ _).mp
    (standardMatrixQuantumNewton1995 hq (n + m) L (Reflection.generators_satisfy _) hd hw
      (i := m + 2) (by omega) (by omega))
  have h := congrArg f hN
  simp only [map_add, map_sum, map_mul, map_zero, map_smul] at h
  have hsum' : (∑ i ∈ Finset.range (m + 2), ((-1 : K) ^ (m + 2 - i)) •
      (f (standardPowerSum1995 q L (m + 2 - i)) * f (universalStandardMinor q (n + m) i))) = 0 := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show f (standardPowerSum1995 q L (m + 2 - i)) = s (m + 2 - i) from
      specialize_powerSum hq n (m + 1) (by omega),
      show f (universalStandardMinor q (n + m) i) = τ i from
        specialize_minor hq n m hd hw (by omega)]
  change newtonWeight q (m + 2) • f (universalStandardMinor q (n + m) (m + 2)) + _ = 0 at h
  rw [hsum', add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (hw _ (by omega) (by omega))

section Coordinates

open StandardPBW

/-- Embed the two indices of a matrix entry into the terminal block. -/
def tailPair (n m : ℕ) (a : Fin m × Fin m) : Fin (n + m) × Fin (n + m) :=
  (tailEmbedding n m a.1, tailEmbedding n m a.2)

theorem tailPair_lex_le_iff (n m : ℕ) (a b : Fin m × Fin m) :
    toLex (tailPair n m a) ≤ toLex (tailPair n m b) ↔ toLex a ≤ toLex b := by
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex]
  simp only [tailPair, (tailEmbedding n m).lt_iff_lt, (tailEmbedding n m).le_iff_le,
    (tailEmbedding n m).injective.eq_iff]

theorem tailPair_injective (n m : ℕ) : Function.Injective (tailPair n m) := by
  intro a b h
  exact Prod.ext ((tailEmbedding n m).injective (congrArg Prod.fst h))
    ((tailEmbedding n m).injective (congrArg Prod.snd h))

/-- An ordered word in the terminal block viewed as an ordered word in
the original matrix. -/
def tailOrderedWord (n m : ℕ) (w : OrderedWord (Fin m)) : OrderedWord (Fin (n + m)) :=
  ⟨w.val.map (tailPair n m), List.pairwise_map.mpr <| w.prop.imp fun {a b} h =>
    (tailPair_lex_le_iff n m a b).mpr h⟩

@[simp] theorem tailOrderedWord_val (n m : ℕ) (w : OrderedWord (Fin m)) :
    (tailOrderedWord n m w).val = w.val.map (tailPair n m) := rfl

theorem tailOrderedWord_injective (n m : ℕ) : Function.Injective (tailOrderedWord n m) := by
  intro a b h
  apply Subtype.ext
  exact (tailPair_injective n m).list_map (congrArg Subtype.val h)

private theorem exists_list_map_eq_of_range {α β : Type*} (f : α → β) (w : List β)
    (h : ∀ x ∈ w, x ∈ Set.range f) : ∃ v : List α, v.map f = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨a, rfl⟩ := h a List.mem_cons_self
    obtain ⟨v, hv⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact ⟨a :: v, by rw [List.map_cons, hv]⟩

theorem exists_tailOrderedWord_eq (n m : ℕ) (w : OrderedWord (Fin (n + m)))
    (h : ∀ a ∈ w.val, a ∈ Set.range (tailPair n m)) : ∃ v, tailOrderedWord n m v = w := by
  obtain ⟨v, hv⟩ := exists_list_map_eq_of_range (tailPair n m) w.val h
  have hs : (v.map (tailPair n m)).Pairwise (fun a b => toLex a ≤ toLex b) := hv.symm ▸ w.prop
  exact ⟨⟨v, (List.pairwise_map.mp hs).imp fun {a b} hab =>
    (tailPair_lex_le_iff n m a b).mp hab⟩, Subtype.ext hv⟩

theorem specialize_wordProduct_tail (q : K) (n m : ℕ) (w : List (Fin m × Fin m)) :
    specialize q n m (wordProduct (Reflection.generators (standardR q)) (w.map (tailPair n m))) =
      wordProduct (Reflection.generators (standardR q)) w := by
  induction w with
  | nil => exact map_one _
  | cons a b ih =>
    let G := Reflection.generators (standardR (ι := Fin (n + m)) q)
    let L := Reflection.generators (standardR (ι := Fin m) q)
    change specialize q n m (G (tailEmbedding n m a.1) (tailEmbedding n m a.2) *
      wordProduct G (b.map (tailPair n m))) = L a.1 a.2 * wordProduct L b
    rw [map_mul, ih, specialize_generators]
    exact congrArg (· * wordProduct L b) (pad_apply_image (tailEmbedding n m).toEmbedding L a.1 a.2)

theorem specialize_wordProduct_eq_zero_of_mem_not_range (q : K) (n m : ℕ)
    (w : List (Fin (n + m) × Fin (n + m))) {a : Fin (n + m) × Fin (n + m)} (ha : a ∈ w)
    (h : a ∉ Set.range (tailPair n m)) :
    specialize q n m (wordProduct (Reflection.generators (standardR q)) w) = 0 := by
  rw [wordProduct, map_list_prod, List.map_map]
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨a, ha, ?_⟩
  rw [Function.comp_apply, specialize_generators]
  by_cases hi : a.1 ∈ Set.range (tailEmbedding n m)
  · by_cases hj : a.2 ∈ Set.range (tailEmbedding n m)
    · obtain ⟨i, hei⟩ := hi
      obtain ⟨j, hej⟩ := hj
      exact (h ⟨(i, j), Prod.ext hei hej⟩).elim
    · exact pad_apply_col (tailEmbedding n m).toEmbedding _ _ _ hj
  · exact pad_apply_row (tailEmbedding n m).toEmbedding _ _ _ hi

variable [CharZero K]

/-- The coefficient of a word supported in the terminal block is unchanged
by specialization to that block. -/
theorem specialize_orderedCoordinate (q : Kˣ) (n m : ℕ) (w : OrderedWord (Fin m))
    (x : Reflection.Algebra (standardR (ι := Fin (n + m)) (q : K))) :
    (standardOrderedBasis q).coord w (specialize (q : K) n m x) =
      (standardOrderedBasis q).coord (tailOrderedWord n m w) x := by
  classical
  let f := specialize (q : K) n m
  let B := standardOrderedBasis (I := Fin (n + m)) q
  let b := standardOrderedBasis (I := Fin m) q
  let C := (b.coord w).comp f.toLinearMap
  let D := B.coord (tailOrderedWord n m w)
  have h : C = D := by
    apply B.ext
    intro v
    have hf : f (B v) = specialize (q : K) n m
        (wordProduct (Reflection.generators (standardR (q : K))) v.val) := by
      rw [show B v = _ from standardOrderedBasis_apply q v]
    change b.coord w (f (B v)) = B.coord (tailOrderedWord n m w) (B v)
    by_cases hv : ∀ a ∈ v.val, a ∈ Set.range (tailPair n m)
    · obtain ⟨u, rfl⟩ := exists_tailOrderedWord_eq n m v hv
      rw [hf, tailOrderedWord_val, specialize_wordProduct_tail, ← standardOrderedBasis_apply q u]
      change b.coord w (b u) = _
      rw [Module.Basis.coord_apply, Module.Basis.coord_apply, b.repr_self_apply, B.repr_self_apply]
      simp only [(tailOrderedWord_injective n m).eq_iff]
    · push Not at hv
      obtain ⟨a, ha, hna⟩ := hv
      rw [hf, specialize_wordProduct_eq_zero_of_mem_not_range (q : K) n m v.val ha hna, map_zero,
        Module.Basis.coord_apply, B.repr_self_apply]
      have hne : v ≠ tailOrderedWord n m w := by
        intro he
        rw [he, tailOrderedWord_val] at ha
        obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
        exact hna ⟨a', rfl⟩
      rw [ite_eq_right hne]
  exact LinearMap.congr_fun h x

/-- In degree one above a positive terminal rank, no word supported
entirely in that block occurs in the characteristic coefficient. -/
theorem specialize_succ_rank_minor_tailCoordinate_eq_zero (q : Kˣ) (n m : ℕ) (hn : 0 < n)
    (hd : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + m + 1 → newtonWeight (q : K) k ≠ 0)
    (w : OrderedWord (Fin (n + (m + 1))))
    (h : ∀ a ∈ w.val, a ∈ Set.range (tailPair n (m + 1))) :
    (standardOrderedBasis q).coord w (universalStandardMinor (q : K) (n + m) (m + 2)) = 0 := by
  obtain ⟨v, rfl⟩ := exists_tailOrderedWord_eq n (m + 1) w h
  rw [← specialize_orderedCoordinate, specialize_minor_succ_rank_eq_zero q.ne_zero n m hn hd hw, map_zero]

end Coordinates

end

end QuantumCharacteristicIdentities.StandardCorner
