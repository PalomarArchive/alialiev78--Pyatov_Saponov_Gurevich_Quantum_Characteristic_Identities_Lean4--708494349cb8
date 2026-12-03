module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel

/-! # Leading terms from a triangular presentation

The additive weight of a word determines a filtration. If reversing a
pair changes it by a unit coefficient plus terms of strictly smaller
weight, reordering any word preserves its leading monomial, up to a unit.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.PBWLeading

variable {K A α : Type*} [Field K] [Ring A] [Algebra K A]

/-- Evaluate a word in generators from left to right. -/
def wordValue (X : α → A) (w : List α) : A := (w.map X).prod

/-- Add the weights of the letters in a word. -/
def wordWeight (wt : α → ℕ) (w : List α) : ℕ := (w.map wt).sum

@[simp] theorem wordValue_nil (X : α → A) : wordValue X [] = 1 := rfl
@[simp] theorem wordValue_cons (X : α → A) (a : α) (w : List α) :
    wordValue X (a :: w) = X a * wordValue X w := rfl
@[simp] theorem wordValue_append (X : α → A) (w v : List α) :
    wordValue X (w ++ v) = wordValue X w * wordValue X v := by
  simp [wordValue]
@[simp] theorem wordValue_singleton (X : α → A) (a : α) : wordValue X [a] = X a := by
  simp [wordValue]
@[simp] theorem wordWeight_nil (wt : α → ℕ) : wordWeight wt [] = 0 := rfl
@[simp] theorem wordWeight_cons (wt : α → ℕ) (a : α) (w : List α) :
    wordWeight wt (a :: w) = wt a + wordWeight wt w := rfl
@[simp] theorem wordWeight_append (wt : α → ℕ) (w v : List α) :
    wordWeight wt (w ++ v) = wordWeight wt w + wordWeight wt v := by
  simp [wordWeight]
@[simp] theorem wordWeight_singleton (wt : α → ℕ) (a : α) : wordWeight wt [a] = wt a := by
  simp [wordWeight]

theorem wordWeight_perm (wt : α → ℕ) {w v : List α} (h : w.Perm v) :
    wordWeight wt w = wordWeight wt v := (h.map wt).sum_eq

/-- Span of values of words of strictly smaller total weight than the given threshold. -/
def lowerWordSpan (X : α → A) (wt : α → ℕ) (d : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ w, wordWeight wt w < d ∧ x = wordValue X w}

theorem wordValue_mem_lowerWordSpan (X : α → A) {wt : α → ℕ} {d : ℕ} {w : List α}
    (hw : wordWeight wt w < d) :
    wordValue X w ∈ lowerWordSpan (K := K) X wt d :=
  Submodule.subset_span ⟨w, hw, rfl⟩

theorem lowerWordSpan_mono {X : α → A} {wt : α → ℕ} {d e : ℕ} (h : d ≤ e) :
    lowerWordSpan (K := K) X wt d ≤ lowerWordSpan X wt e := by
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans_le h, rfl⟩

theorem lower_mul_word (X : α → A) (wt : α → ℕ) {d : ℕ} {x : A}
    (hx : x ∈ lowerWordSpan (K := K) X wt d) (v : List α) :
    x * wordValue X v ∈ lowerWordSpan (K := K) X wt (d + wordWeight wt v) := by
  let f := LinearMap.mulRight K (wordValue X v)
  have h : lowerWordSpan (K := K) X wt d ≤ (lowerWordSpan X wt (d + wordWeight wt v)).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change wordValue X w * wordValue X v ∈ _
    rw [← wordValue_append]
    exact wordValue_mem_lowerWordSpan X (by simpa only [wordWeight_append] using Nat.add_lt_add_right hw _)
  exact h hx

theorem word_mul_lower (X : α → A) (wt : α → ℕ) {d : ℕ} {x : A}
    (hx : x ∈ lowerWordSpan (K := K) X wt d) (v : List α) :
    wordValue X v * x ∈ lowerWordSpan (K := K) X wt (wordWeight wt v + d) := by
  let f := LinearMap.mulLeft K (wordValue X v)
  have h : lowerWordSpan (K := K) X wt d ≤ (lowerWordSpan X wt (wordWeight wt v + d)).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change wordValue X v * wordValue X w ∈ _
    rw [← wordValue_append]
    exact wordValue_mem_lowerWordSpan X (by simpa only [wordWeight_append] using Nat.add_lt_add_left hw _)
  exact h hx

theorem lower_mul_lower (X : α → A) (wt : α → ℕ) {d e : ℕ} {x y : A}
    (hx : x ∈ lowerWordSpan (K := K) X wt d) (hy : y ∈ lowerWordSpan (K := K) X wt e) :
    x * y ∈ lowerWordSpan (K := K) X wt (d + e) := by
  let f := LinearMap.mulLeft K x
  have h : lowerWordSpan (K := K) X wt e ≤ (lowerWordSpan X wt (d + e)).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact lowerWordSpan_mono (Nat.add_le_add_left hw.le _) (lower_mul_word X wt hx w)
  exact h hy

/-- Swapping a pair only changes its leading scalar, with a remainder of smaller weight. -/
def FilteredSwap (X : α → A) (wt : α → ℕ) (q : Kˣ) (κ : α → α → ℤ) : Prop :=
  ∀ a b, X a * X b - ((q ^ κ a b : Kˣ) : K) • (X b * X a) ∈
    lowerWordSpan (K := K) X wt (wt a + wt b)

section Ordered

variable [LinearOrder α]

/-- The index type of an ordered word basis. -/
abbrev OrderedWord (α : Type*) [LinearOrder α] := {w : List α // w.Pairwise (· ≤ ·)}

theorem orderedInsert_pairwise (a : α) {w : List α} (hw : w.Pairwise (· ≤ ·)) :
    (w.orderedInsert (· ≤ ·) a).Pairwise (· ≤ ·) :=
  List.Pairwise.orderedInsert a w hw

/-- The exponent accumulated by inserting the left-most letter into an ordered word. -/
def insertionExponent (κ : α → α → ℤ) (a : α) : List α → ℤ
  | [] => 0
  | b :: v => if a ≤ b then 0 else κ a b + insertionExponent κ a v

theorem wordWeight_orderedInsert (wt : α → ℕ) (a : α) (w : List α) :
    wordWeight wt (w.orderedInsert (· ≤ ·) a) = wt a + wordWeight wt w := by
  simpa using wordWeight_perm wt (w.perm_orderedInsert (· ≤ ·) a)

theorem insertion_filtered {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (a : α) (w : List α) :
    X a * wordValue X w -
      ((q ^ insertionExponent κ a w : Kˣ) : K) • wordValue X (w.orderedInsert (· ≤ ·) a) ∈
        lowerWordSpan (K := K) X wt (wt a + wordWeight wt w) := by
  induction w with
  | nil => simp [insertionExponent]
  | cons b w ih =>
    by_cases hab : a ≤ b
    · simp [insertionExponent, hab]
    · let c : K := (q ^ κ a b : Kˣ)
      let e : K := (q ^ insertionExponent κ a w : Kˣ)
      let S := lowerWordSpan (K := K) X wt (wt a + (wt b + wordWeight wt w))
      have h₁ :
          (X a * X b - c • (X b * X a)) * wordValue X w ∈ S := by
        simpa [S, Nat.add_assoc, c] using lower_mul_word X wt (hSwap a b) w
      have h₂ : X b * (X a * wordValue X w -
          e • wordValue X (w.orderedInsert (· ≤ ·) a)) ∈ S := by
        simpa [S, Nat.add_left_comm, e] using word_mul_lower X wt ih [b]
      rw [wordValue_cons, List.orderedInsert_of_not_le _ w hab, wordValue_cons, wordWeight_cons,
        insertionExponent, ite_eq_right hab, zpow_add, Units.val_mul]
      convert S.add_mem h₁ (S.smul_mem c h₂) using 1
      simp only [sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
      abel

/-- Inserting a letter preserves the ordered word index. -/
def insertWord (a : α) (w : OrderedWord α) : OrderedWord α :=
  ⟨w.val.orderedInsert (· ≤ ·) a, orderedInsert_pairwise a w.prop⟩

theorem insertWord_injective (a : α) : Function.Injective (insertWord a) := by
  intro w v h
  have he := congrArg Subtype.val h
  change w.val.orderedInsert (· ≤ ·) a = v.val.orderedInsert (· ≤ ·) a at he
  have hp : (a :: w.val).Perm (a :: v.val) :=
    ((w.val.perm_orderedInsert (· ≤ ·) a).symm.trans (he ▸ List.Perm.refl _)).trans
      (v.val.perm_orderedInsert (· ≤ ·) a)
  apply Subtype.ext
  exact (List.Perm.cons_inv hp).eq_of_pairwise (fun _ _ _ _ => le_antisymm) w.prop v.prop

/-- Sorting a word changes its leading scalar by a unit and preserves its multiset. -/
theorem straighten {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (w : List α) :
    ∃ (v : OrderedWord α) (c : Kˣ), w.Perm v.val ∧
      wordValue X w - (c : K) • wordValue X v.val ∈ lowerWordSpan (K := K) X wt (wordWeight wt w) := by
  induction w with
  | nil => exact ⟨⟨[], List.Pairwise.nil⟩, 1, List.Perm.nil, by simp⟩
  | cons a w ih =>
    obtain ⟨v, c, hp, hc⟩ := ih
    refine ⟨insertWord a v, c * q ^ insertionExponent κ a v.val,
      (hp.cons a).trans (v.val.perm_orderedInsert (· ≤ ·) a).symm, ?_⟩
    have h₁ : X a * (wordValue X w - (c : K) • wordValue X v.val) ∈
        lowerWordSpan (K := K) X wt (wt a + wordWeight wt w) := by
      simpa using word_mul_lower X wt hc [a]
    have h₂ : X a * wordValue X v.val -
        ((q ^ insertionExponent κ a v.val : Kˣ) : K) • wordValue X (insertWord a v).val ∈
          lowerWordSpan (K := K) X wt (wt a + wordWeight wt w) := by
      rw [wordWeight_perm wt hp]
      exact insertion_filtered hSwap a v.val
    have H := (lowerWordSpan (K := K) X wt (wt a + wordWeight wt w)).add_mem
      h₁ ((lowerWordSpan (K := K) X wt (wt a + wordWeight wt w)).smul_mem (c : K) h₂)
    rw [wordValue_cons, wordWeight_cons, Units.val_mul]
    convert H using 1
    simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul]
    abel

/-- The raw filtered span is already spanned by ordered words of the same weight bound. -/
theorem lowerWordSpan_eq_ordered {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (d : ℕ) :
    lowerWordSpan (K := K) X wt d = Submodule.span K
      {x | ∃ w : OrderedWord α, wordWeight wt w.val < d ∧ x = wordValue X w.val} := by
  let P := Submodule.span K {x | ∃ w : OrderedWord α, wordWeight wt w.val < d ∧ x = wordValue X w.val}
  have H (m : ℕ) : ∀ w : List α, wordWeight wt w = m → m < d → wordValue X w ∈ P := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro w hw hm
      obtain ⟨v, c, hp, hc⟩ := straighten hSwap w
      have hs : lowerWordSpan (K := K) X wt m ≤ P := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v, hv, rfl⟩
        exact ih _ hv v rfl (hv.trans hm)
      rw [hw] at hc
      have ht : wordValue X v.val ∈ P := Submodule.subset_span
        ⟨v, by rw [← wordWeight_perm wt hp, hw]; exact hm, rfl⟩
      exact (sub_add_cancel (wordValue X w) ((c : K) • wordValue X v.val)) ▸
        P.add_mem (hs hc) (P.smul_mem _ ht)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact H _ w rfl hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact wordValue_mem_lowerWordSpan X hw


/-- The exponent for commuting one letter past a word. -/
def wordExponent (κ : α → α → ℤ) (a : α) (w : List α) : ℤ := (w.map (κ a)).sum

omit [LinearOrder α] in
theorem commute_word_filtered {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (a : α) (w : List α) :
    X a * wordValue X w - ((q ^ wordExponent κ a w : Kˣ) : K) •
      (wordValue X w * X a) ∈ lowerWordSpan (K := K) X wt (wt a + wordWeight wt w) := by
  induction w with
  | nil => simp [wordExponent]
  | cons b w ih =>
    let c : K := (q ^ κ a b : Kˣ)
    let e : K := (q ^ wordExponent κ a w : Kˣ)
    let S := lowerWordSpan (K := K) X wt (wt a + (wt b + wordWeight wt w))
    have h₁ : (X a * X b - c • (X b * X a)) * wordValue X w ∈ S := by
      simpa [S, Nat.add_assoc, c] using lower_mul_word X wt (hSwap a b) w
    have h₂ : X b * (X a * wordValue X w - e • (wordValue X w * X a)) ∈ S := by
      simpa [S, Nat.add_left_comm, e] using word_mul_lower X wt ih [b]
    simp only [wordValue_cons, wordWeight_cons, wordExponent, List.map_cons, List.sum_cons,
      zpow_add, Units.val_mul]
    convert S.add_mem h₁ (S.smul_mem c h₂) using 1
    simp only [sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
    abel

theorem insertWord_perm (a : α) (w : OrderedWord α) :
    (a :: w.val).Perm (insertWord a w).val :=
  (w.val.perm_orderedInsert (· ≤ ·) a).symm

@[simp] theorem wordWeight_insertWord (wt : α → ℕ) (a : α) (w : OrderedWord α) :
    wordWeight wt (insertWord a w).val = wt a + wordWeight wt w.val :=
  wordWeight_orderedInsert wt a w.val

/-- Right multiplication by a generator has a single leading ordered word. -/
theorem right_insert_filtered {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}
    (hSwap : FilteredSwap X wt q κ) (a : α) (w : OrderedWord α) :
    ∃ c : Kˣ, wordValue X w.val * X a - (c : K) • wordValue X (insertWord a w).val ∈
      lowerWordSpan (K := K) X wt (wt a + wordWeight wt w.val) := by
  obtain ⟨v, c, hp, hc⟩ := straighten hSwap (w.val ++ [a])
  have hperm : v.val.Perm (insertWord a w).val :=
    hp.symm.trans ((List.perm_append_comm.trans (insertWord_perm a w)))
  have he : v = insertWord a w := Subtype.ext
    (hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) v.prop (insertWord a w).prop)
  subst v
  exact ⟨c, by simpa [Nat.add_comm] using hc⟩

variable {X : α → A} {wt : α → ℕ} {q : Kˣ} {κ : α → α → ℤ}

/-- A basis coefficient at or above the bound of a strict filtered span vanishes. -/
theorem coeff_eq_zero_of_mem_lower (hSwap : FilteredSwap X wt q κ)
    (B : Module.Basis (OrderedWord α) K A) (hB : ∀ w, B w = wordValue X w.val)
    {x : A} {d : ℕ} (hx : x ∈ lowerWordSpan (K := K) X wt d)
    {v : OrderedWord α} (hv : d ≤ wordWeight wt v.val) : B.repr x v = 0 := by
  classical
  rw [lowerWordSpan_eq_ordered hSwap] at hx
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hB, Module.Basis.repr_self, Finsupp.single_apply]
    have hne : w ≠ v := fun h => hv.not_gt (h ▸ hw)
    split_ifs with h <;> simp_all
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c y _ hy
    simp [hy]

private theorem right_insert_repr (hSwap : FilteredSwap X wt q κ)
    (B : Module.Basis (OrderedWord α) K A) (hB : ∀ w, B w = wordValue X w.val)
    (a : α) (w : OrderedWord α) :
    ∃ c : Kˣ, ∀ v : OrderedWord α, wt a + wordWeight wt w.val ≤ wordWeight wt v.val →
      B.repr (wordValue X w.val * X a) v = if v = insertWord a w then (c : K) else 0 := by
  classical
  obtain ⟨c, hc⟩ := right_insert_filtered hSwap a w
  refine ⟨c, fun v hv => ?_⟩
  have h := coeff_eq_zero_of_mem_lower hSwap B hB hc hv
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, ← hB (insertWord a w), Module.Basis.repr_self] at h
  rw [sub_eq_zero.mp h, Finsupp.single_apply]
  simp only [eq_comm, smul_eq_mul, mul_ite, mul_one, mul_zero]

private theorem commute_word_repr (hSwap : FilteredSwap X wt q κ)
    (B : Module.Basis (OrderedWord α) K A) (hB : ∀ w, B w = wordValue X w.val)
    (a : α) (w v : OrderedWord α) (hv : wt a + wordWeight wt w.val ≤ wordWeight wt v.val) :
    B.repr (X a * wordValue X w.val) v = ((q ^ wordExponent κ a w.val : Kˣ) : K) *
      B.repr (wordValue X w.val * X a) v := by
  have h := coeff_eq_zero_of_mem_lower hSwap B hB (commute_word_filtered hSwap a w.val) hv
  exact sub_eq_zero.mp (by simpa only [map_sub, Finsupp.sub_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul] using h)

private theorem mulLeft_repr_sum (X : α → A) (a : α) (p : A) (B : Module.Basis (OrderedWord α) K A)
    (v : OrderedWord α) :
    B.repr (X a * p) v =
      ∑ w ∈ (B.repr p).support, (B.repr p w) * B.repr (X a * B w) v := by
  have h := B.linearCombination_repr p
  simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h
  conv_lhs => rw [← h]
  simp [Finset.mul_sum, smul_eq_mul]

private theorem mulRight_repr_sum (X : α → A) (a : α) (p : A) (B : Module.Basis (OrderedWord α) K A)
    (v : OrderedWord α) :
    B.repr (p * X a) v =
      ∑ w ∈ (B.repr p).support, (B.repr p w) * B.repr (B w * X a) v := by
  have h := B.linearCombination_repr p
  simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h
  conv_lhs => rw [← h]
  simp [Finset.sum_mul, smul_eq_mul]

/-- A maximal-weight coefficient of a central element satisfies each of
the skew commutation equations independently. In particular, ties at the
same weight cannot cancel across different ordered words. -/
theorem central_top_word_radical (hSwap : FilteredSwap X wt q κ)
    (B : Module.Basis (OrderedWord α) K A) (hB : ∀ w, B w = wordValue X w.val)
    (hq : ∀ m : ℤ, q ^ m = 1 → m = 0)
    {z : A} (hz : ∀ a, X a * z = z * X a)
    (w : OrderedWord α) (hw : B.repr z w ≠ 0)
    (hmax : ∀ v, B.repr z v ≠ 0 → wordWeight wt v.val ≤ wordWeight wt w.val) (a : α) :
    wordExponent κ a w.val = 0 := by
  classical
  let t := insertWord a w
  have hv (v : OrderedWord α) (hv : v ∈ (B.repr z).support) :
      wt a + wordWeight wt v.val ≤ wordWeight wt t.val := by
    rw [show wordWeight wt t.val = wt a + wordWeight wt w.val from wordWeight_insertWord ..]
    exact Nat.add_le_add_left (hmax v (Finsupp.mem_support_iff.mp hv)) _
  have hright (v : OrderedWord α) (hv' : v ∈ (B.repr z).support) (hne : v ≠ w) :
      B.repr (wordValue X v.val * X a) t = 0 := by
    obtain ⟨c, hc⟩ := right_insert_repr hSwap B hB a v
    have hn : t ≠ insertWord a v := fun he => hne ((insertWord_injective a he).symm)
    rw [hc t (hv v hv'), ite_eq_right hn]
  have hleft (v : OrderedWord α) (hv' : v ∈ (B.repr z).support) (hne : v ≠ w) :
      B.repr (X a * wordValue X v.val) t = 0 := by
    rw [commute_word_repr hSwap B hB a v t (hv v hv'), hright v hv' hne, mul_zero]
  have hws : w ∈ (B.repr z).support := Finsupp.mem_support_iff.mpr hw
  have hs := congrArg (fun x => B.repr x t) (hz a)
  rw [mulLeft_repr_sum, mulRight_repr_sum] at hs
  simp only [hB] at hs
  rw [Finset.sum_eq_single w (fun v hv' hne => by rw [hleft v hv' hne, mul_zero])
      (fun h => (h hws).elim),
    Finset.sum_eq_single w (fun v hv' hne => by rw [hright v hv' hne, mul_zero])
      (fun h => (h hws).elim),
    commute_word_repr hSwap B hB a w t (hv w hws)] at hs
  obtain ⟨c, hc⟩ := right_insert_repr hSwap B hB a w
  rw [hc t (hv w hws), ite_eq_left (show t = insertWord a w from rfl)] at hs
  have he := mul_right_cancel₀ c.ne_zero ((mul_left_cancel₀ hw hs).trans (one_mul (c : K)).symm)
  exact hq _ (Units.ext he)

end Ordered

end QuantumCharacteristicIdentities.PBWLeading
