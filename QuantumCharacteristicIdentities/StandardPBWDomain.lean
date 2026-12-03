module

public import QuantumCharacteristicIdentities.StandardPBWLeadingBasis
public import QuantumCharacteristicIdentities.StandardPBWWeightedBridge
public import QuantumCharacteristicIdentities.StandardCenterIndependence
public import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Prod.Lex

/-! # Leading coordinates of ordered products -/

@[expose] public section

namespace QuantumCharacteristicIdentities.PBWLeading

open Module

noncomputable section

variable {ι K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The span of basis vectors of weight strictly less than `d`. -/
def lowerBasisSpan (b : Basis ι K A) (weight : ι → ℕ) (d : ℕ) : Submodule K A :=
  Submodule.span K (b '' {i | weight i < d})

/-- Strictly lower support is equivalent to membership in the lower basis span. -/
theorem mem_lowerBasisSpan_iff (b : Basis ι K A) (weight : ι → ℕ) (d : ℕ) (x : A) :
    x ∈ lowerBasisSpan b weight d ↔ ∀ i, d ≤ weight i → b.repr x i = 0 := by
  classical
  constructor
  · intro hx i hi
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := fun h => (not_lt_of_ge hi) (h ▸ hj)
      simp [hji]
    · simp
    · intro x y _ _ hx' hy'
      simp [hx', hy']
    · intro a x _ hx'
      simp [hx']
  · intro hx
    have he : (∑ i ∈ (b.repr x).support, b.repr x i • b i) = x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
    rw [← he]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    exact lt_of_not_ge fun h => (Finsupp.mem_support_iff.mp hi) (hx i h)

/-- A congruence modulo lower weight determines all coordinates at or above the cutoff. -/
theorem repr_eq_of_sub_smul_mem_lowerBasisSpan (b : Basis ι K A) (weight : ι → ℕ)
    {d : ℕ} {x : A} {c : K} {j : ι}
    (h : x - c • b j ∈ lowerBasisSpan b weight d) {i : ι} (hi : d ≤ weight i) :
    b.repr x i = b.repr (c • b j) i := by
  classical
  have hz := (mem_lowerBasisSpan_iff b weight d _).mp h i hi
  simpa only [map_sub, Finsupp.sub_apply, sub_eq_zero] using hz

/-- A product congruence with a unit coefficient has precisely one coordinate
at or above the weight of its displayed basis term. -/
theorem repr_eq_ite_of_sub_smul_mem_lowerBasisSpan (b : Basis ι K A) (weight : ι → ℕ)
    {x : A} {c : K} {j : ι} (h : x - c • b j ∈ lowerBasisSpan b weight (weight j))
    {i : ι} (hi : weight j ≤ weight i) :
    letI := Classical.decEq ι
    b.repr x i = if j = i then c else 0 := by
  classical
  rw [repr_eq_of_sub_smul_mem_lowerBasisSpan b weight h hi, map_smul, Finsupp.smul_apply,
    Basis.repr_self_apply]
  split_ifs <;> simp_all

section Domain

variable {Γ : Type*} [LinearOrder Γ] [AddCommMonoid Γ]

/-- If a basis product has a nonzero highest coordinate with additive index,
then the product of two nonzero finite combinations cannot vanish. -/
theorem noZeroDivisors_of_basisProduct_leading
    (b : Basis ι K A) (key : ι → Γ) (merge : ι → ι → ι)
    (hkey : Function.Injective key) (hmerge : ∀ i j, key (merge i j) = key i + key j)
    (hstrict : ∀ {a a' : Γ}, a < a' → ∀ c : Γ, a + c < a' + c)
    (hprod : ∀ i j, b.repr (b i * b j) (merge i j) ≠ 0)
    (hzero : ∀ i j w, key (merge i j) < key w → b.repr (b i * b j) w = 0) :
    NoZeroDivisors A := by
  classical
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra! hn
  have hx : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h =>
    hn.1 (b.repr.injective (h.trans (map_zero _).symm)))
  have hy : (b.repr y).support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h =>
    hn.2 (b.repr.injective (h.trans (map_zero _).symm)))
  obtain ⟨u, hu, hux⟩ := Finset.exists_max_image _ key hx
  obtain ⟨v, hv, hvy⟩ := Finset.exists_max_image _ key hy
  let w := merge u v
  have strict_of_ne {i j : ι} (hi : i ∈ (b.repr x).support) (hj : j ∈ (b.repr y).support)
      (hne : i ≠ u ∨ j ≠ v) : key (merge i j) < key w := by
    have hi' := hux i hi
    have hj' := hvy j hj
    rw [hmerge, show key w = key u + key v from hmerge u v]
    rcases hne with hne | hne
    · have hi'' := lt_of_le_of_ne hi' (fun e => hne (hkey e))
      exact (hstrict hi'' _).trans_le (by
        rcases hj'.eq_or_lt with h | h
        · rw [h]
        · simpa only [add_comm] using (hstrict h (key u)).le)
    · have hj'' := lt_of_le_of_ne hj' (fun e => hne (hkey e))
      have ha : key i + key j < key i + key v := by
        simpa only [add_comm] using hstrict hj'' (key i)
      exact ha.trans_le (by
        rcases hi'.eq_or_lt with h | h
        · rw [h]
        · exact (hstrict h _).le)
  have hsum := congrArg (b.coord w)
    (LinearMap.sum_repr_mul_repr_mul b b (B := LinearMap.mul K A) x y)
  simp only [LinearMap.mul_apply', Finsupp.sum, map_sum, map_smul, Basis.coord_apply,
    hxy, map_zero, smul_eq_mul] at hsum
  rw [Finset.sum_eq_single u] at hsum
  · rw [Finset.sum_eq_single v] at hsum
    · exact (mul_ne_zero (Finsupp.mem_support_iff.mp hu)
        (mul_ne_zero (Finsupp.mem_support_iff.mp hv) (hprod u v))) hsum
    · intro j hj hne
      rw [hzero u j w (strict_of_ne hu hj (Or.inr hne)), mul_zero, mul_zero]
    · exact fun h => (h hv).elim
  · intro i hi hne
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero i j w (strict_of_ne hi hj (Or.inl hne)), mul_zero, mul_zero]
  · exact fun h => (h hu).elim

end Domain

section Ordered

variable {α : Type*} [LinearOrder α]

/-- The ordered word with the combined multiset of two ordered words. -/
def mergeWords (u v : OrderedWord α) : OrderedWord α :=
  ⟨(u.val ++ v.val).mergeSort (· ≤ ·), List.pairwise_mergeSort' (· ≤ ·) _⟩

theorem mergeWords_perm (u v : OrderedWord α) : (u.val ++ v.val).Perm (mergeWords u v).val :=
  (List.mergeSort_perm _ _).symm

@[simp]
theorem mergeWords_multiset (u v : OrderedWord α) :
    ((mergeWords u v).val : Multiset α) = (u.val : Multiset α) + (v.val : Multiset α) := by
  rw [Multiset.coe_add]
  exact Multiset.coe_eq_coe.mpr (mergeWords_perm u v).symm

/-- The finitely supported multiplicities of an ordered word. -/
def wordMultiplicity (u : OrderedWord α) : α →₀ ℕ := (u.val : Multiset α).toFinsupp

theorem wordMultiplicity_injective : Function.Injective (wordMultiplicity (α := α)) := by
  intro u v h
  apply Subtype.ext
  exact (Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)).eq_of_pairwise
    (fun _ _ _ _ => le_antisymm) u.prop v.prop

@[simp]
theorem wordMultiplicity_mergeWords (u v : OrderedWord α) :
    wordMultiplicity (mergeWords u v) = wordMultiplicity u + wordMultiplicity v := by
  rw [wordMultiplicity, mergeWords_multiset, Multiset.toFinsupp_add]
  rfl

@[simp]
theorem wordWeight_mergeWords (wt : α → ℕ) (u v : OrderedWord α) :
    wordWeight wt (mergeWords u v).val = wordWeight wt u.val + wordWeight wt v.val := by
  rw [← wordWeight_perm wt (mergeWords_perm u v), wordWeight_append]

/-- For a PBW basis the lower word span is the coordinate submodule of strictly lower weight. -/
theorem lowerWordSpan_eq_lowerBasisSpan {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (b : Basis (OrderedWord α) K A)
    (hb : ∀ w, b w = wordValue X w.val) (d : ℕ) :
    lowerWordSpan X wt d = lowerBasisSpan b (fun w => wordWeight wt w.val) d := by
  rw [lowerWordSpan_eq_ordered hSwap, lowerBasisSpan]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hlt, rfl⟩
    exact ⟨w, hlt, hb w⟩
  · rintro ⟨w, hlt, rfl⟩
    exact ⟨w, hlt, hb w⟩

/-- The product of two ordered basis vectors has their ordered merge at
the expected weight, with a unit coefficient. -/
theorem basisProduct_sub_smul_merge_mem_lowerBasisSpan
    {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (b : Basis (OrderedWord α) K A)
    (hb : ∀ w, b w = wordValue X w.val) (u v : OrderedWord α) :
    ∃ c : Kˣ, b u * b v - (c : K) • b (mergeWords u v) ∈
      lowerBasisSpan b (fun w => wordWeight wt w.val) (wordWeight wt u.val + wordWeight wt v.val) := by
  obtain ⟨uv, c, hperm, hlt⟩ := straighten hSwap (u.val ++ v.val)
  have hmerge : uv = mergeWords u v := Subtype.ext <|
    (hperm.symm.trans (mergeWords_perm u v)).eq_of_pairwise
      (fun _ _ _ _ => le_antisymm) uv.prop (mergeWords u v).prop
  refine ⟨c, ?_⟩
  rw [← lowerWordSpan_eq_lowerBasisSpan hSwap b hb, hb u, hb v, ← wordValue_append,
    ← wordWeight_append, ← hmerge, hb uv]
  exact hlt

/-- At the expected weight of an ordered product, the merged word is the
only nonzero PBW coordinate. Its coefficient is a unit. -/
theorem basisProduct_repr_at_leadingWeight {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (b : Basis (OrderedWord α) K A)
    (hb : ∀ w, b w = wordValue X w.val) (u v : OrderedWord α) :
    ∃ c : Kˣ, ∀ w, wordWeight wt u.val + wordWeight wt v.val ≤ wordWeight wt w.val →
      letI := Classical.decEq (OrderedWord α)
      b.repr (b u * b v) w = if mergeWords u v = w then (c : K) else 0 := by
  obtain ⟨c, h⟩ := basisProduct_sub_smul_merge_mem_lowerBasisSpan hSwap b hb u v
  refine ⟨c, fun w hw => ?_⟩
  apply repr_eq_ite_of_sub_smul_mem_lowerBasisSpan b (fun z => wordWeight wt z.val)
  · simpa only [wordWeight_mergeWords] using h
  · simpa only [wordWeight_mergeWords] using hw

/-- Compare words first by weight and then by their lexicographic exponent vector. -/
def weightedWordKey (wt : α → ℕ) (u : OrderedWord α) : ℕ ×ₗ Lex (α →₀ ℕ) :=
  toLex (wordWeight wt u.val, toLex (wordMultiplicity u))

theorem weightedWordKey_injective (wt : α → ℕ) : Function.Injective (weightedWordKey wt) := by
  intro u v h
  apply wordMultiplicity_injective
  exact toLex.injective (congrArg Prod.snd (toLex.injective h))

theorem weightedWordKey_add (wt : α → ℕ) (u v : OrderedWord α) :
    weightedWordKey wt (mergeWords u v) = weightedWordKey wt u + weightedWordKey wt v := by
  simp only [weightedWordKey, wordWeight_mergeWords, wordMultiplicity_mergeWords, toLex_add]
  rfl

private theorem weightedWordKey_add_lt_add_right {u v : ℕ ×ₗ Lex (α →₀ ℕ)}
    (h : u < v) (w : ℕ ×ₗ Lex (α →₀ ℕ)) : u + w < v + w := by
  rcases Prod.Lex.lt_iff.mp h with h | ⟨h, h'⟩
  · apply Prod.Lex.lt_iff.mpr
    left
    change (ofLex u).1 + (ofLex w).1 < (ofLex v).1 + (ofLex w).1
    exact Nat.add_lt_add_right h _
  · apply Prod.Lex.lt_iff.mpr
    right
    refine ⟨congrArg (· + (ofLex w).1) h, ?_⟩
    change (ofLex u).2 + (ofLex w).2 < (ofLex v).2 + (ofLex w).2
    exact add_lt_add_left h' _

/-- An ordered monomial basis with unit-coefficient weighted swaps gives a domain. -/
theorem noZeroDivisors_of_orderedBasis {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (b : Basis (OrderedWord α) K A)
    (hb : ∀ w, b w = wordValue X w.val) : NoZeroDivisors A := by
  classical
  apply noZeroDivisors_of_basisProduct_leading b (weightedWordKey wt) mergeWords
    (weightedWordKey_injective wt) (weightedWordKey_add wt) (fun hab c => weightedWordKey_add_lt_add_right hab c)
  · intro u v
    obtain ⟨c, hc⟩ := basisProduct_repr_at_leadingWeight hSwap b hb u v
    rw [hc _ (by simp)]
    simp
  · intro u v w hlt
    obtain ⟨c, hc⟩ := basisProduct_repr_at_leadingWeight hSwap b hb u v
    have hw : wordWeight wt u.val + wordWeight wt v.val ≤ wordWeight wt w.val := by
      simpa only [weightedWordKey, ofLex_toLex, wordWeight_mergeWords] using
        Prod.Lex.monotone_fst_ofLex hlt.le
    have hne : mergeWords u v ≠ w := fun h => (ne_of_lt hlt) (congrArg (weightedWordKey wt) h)
    rw [hc w hw, ite_eq_right hne]

end Ordered

end

end QuantumCharacteristicIdentities.PBWLeading

namespace QuantumCharacteristicIdentities.StandardPBW

variable {K : Type*} [Field K] [CharZero K]

/-- The standard reflection equation algebra has no zero divisors at
every nonzero parameter. -/
theorem standard_noZeroDivisors {N : ℕ} (q : Kˣ) :
    NoZeroDivisors (Reflection.Algebra (standardR (ι := Fin N) (q : K))) :=
  PBWLeading.noZeroDivisors_of_orderedBasis
    (standard_filteredSwap q _ (Reflection.generators_satisfy _))
    (lexOrderedBasis q) (lexOrderedBasis_apply q)

omit [CharZero K] in
/-- The nonvanishing diagonal sum needed for the characteristic formulas follows
from infinite multiplicative order. -/
theorem standardParameter_diag_ne_zero_of_not_root_of_unity (q : Kˣ)
    (horder : ∀ k : ℕ, 0 < k → (q : K) ^ k ≠ 1) : (q : K) + (q : K)⁻¹ ≠ 0 := by
  intro h
  have hq2 : (q : K) ^ 2 + 1 = 0 := by
    have hh := congrArg (fun x : K => (q : K) * x) h
    simpa [mul_add, pow_two, mul_inv_cancel₀ q.ne_zero] using hh
  have hs : (q : K) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hq2
  apply horder 4 (by decide)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs, neg_sq, one_pow]

/-- The determinant of the standard reflection equation algebra is regular
when the characteristic coefficient formulas have nonzero normalizers. -/
theorem standardDeterminant_regular_of_not_root_of_unity (q : Kˣ) (n : ℕ)
    (horder : ∀ k : ℕ, 0 < k → (q : K) ^ k ≠ 1) :
    Function.Injective (GeneralLinear.determinant (q : K) n * ·) := by
  apply (universalStandardMinor_top_regular_iff q.ne_zero n).mp
  intro x y h
  let _ : NoZeroDivisors (GeneralLinear.Base (q : K) n) := standard_noZeroDivisors q
  exact mul_left_cancel₀ (universalStandardMinor_top_ne_zero q.ne_zero n
    (standardParameter_diag_ne_zero_of_not_root_of_unity q horder)
    (fun k hk _ => newtonWeight_ne_zero_of_not_root_of_unity (q : K) q.ne_zero horder hk)) h

/-- The characteristic coefficients are algebraically independent at every
non-root-of-unity parameter, including algebraic parameters. -/
theorem standardMinorParameters_injective_of_not_root_of_unity (q : Kˣ) (n : ℕ)
    (horder : ∀ k : ℕ, 0 < k → (q : K) ^ k ≠ 1) :
    Function.Injective (standardMinorParameters q.ne_zero n
      (standardParameter_diag_ne_zero_of_not_root_of_unity q horder)
      (fun _k hk _ => newtonWeight_ne_zero_of_not_root_of_unity (q : K) q.ne_zero horder hk)) := by
  exact standardMinorParameters_injective_of_noZeroDivisors q.ne_zero n _ _
    (fun m _ _ => standard_noZeroDivisors q)

end QuantumCharacteristicIdentities.StandardPBW
