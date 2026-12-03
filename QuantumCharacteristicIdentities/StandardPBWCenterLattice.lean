module

public import QuantumCharacteristicIdentities.StandardPBWWeighted
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-! # The radical of the leading commutation form of the standard reflection algebra

The radical is supported on the antidiagonals meeting the final column.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped BigOperators

/-- The commutation exponent of a monomial with a single generator. -/
def pbwSkewPairing {n : ℕ} (M : Fin n → Fin n → ℤ) (a c : Fin n) : ℤ :=
  ∑ p : Fin n × Fin n, weightedSkewExponent (a, c) p * M p.1 p.2

variable {I : Type*} [Fintype I] [LinearOrder I]

def pbwPrefixSum (f : I → ℤ) (a : I) : ℤ :=
  ∑ b ∈ Finset.univ.filter (· < a), f b

def pbwRowColDiff (M : I → I → ℤ) (a : I) : ℤ :=
  (∑ b, M a b) - ∑ b, M b a

private theorem comparisonSign_eq {n : ℕ} (a b : Fin n) :
    indexSign a b = 1 - (if b < a then 2 else 0) - (if b = a then 1 else 0) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [indexSign, h, h.not_gt, h.ne']
  · simp [indexSign]
  · simp [indexSign, h, h.not_gt, h.ne]

private theorem sum_comparisonSign {n : ℕ} (f : Fin n → ℤ) (a : Fin n) :
    (∑ b : Fin n, indexSign a b * f b) = (∑ b, f b) - 2 * pbwPrefixSum f a - f a := by
  simp_rw [comparisonSign_eq, sub_mul, one_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul, pbwPrefixSum,
    Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]

omit [LinearOrder I] in
private theorem sum_if_constant (p : Prop) [Decidable p] (f : I → ℤ) :
    (∑ i : I, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  by_cases h : p <;> simp [h]

/-- A prefix-sum expression for the skew form. -/
theorem pbwSkewPairing_eq {n : ℕ} (M : Fin n → Fin n → ℤ) (a c : Fin n) :
    pbwSkewPairing M a c = pbwRowColDiff M a + pbwRowColDiff M c +
      2 * (pbwPrefixSum (fun b => M b c) a - pbwPrefixSum (M a) c) := by
  unfold pbwSkewPairing weightedSkewExponent
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_prod_type,
    sum_if_constant, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sum_comparisonSign]
  unfold pbwRowColDiff
  ring

section Fin

variable {n : ℕ}

def pbwNextIndex (i : Fin n) (h : i.val + 1 < n) : Fin n :=
  ⟨i.val + 1, h⟩

private theorem prefix_next (f : Fin n → ℤ) (i : Fin n) (h : i.val + 1 < n) :
    pbwPrefixSum f (pbwNextIndex i h) = pbwPrefixSum f i + f i := by
  have he : Finset.univ.filter (fun j => j < pbwNextIndex i h) =
      insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    change j.val < i.val + 1 ↔ j = i ∨ j.val < i.val
    rw [← Fin.val_inj]
    omega
  rw [pbwPrefixSum, he, Finset.sum_insert]
  · rw [add_comm]
    rfl
  · simp

/-- A radical exponent is constant across adjacent entries of an antidiagonal. -/
theorem pbwRadical_step (M : Fin n → Fin n → ℤ)
    (hM : ∀ a c, pbwSkewPairing M a c = 0)
    (a c : Fin n) (ha : a.val + 1 < n) (hc : c.val + 1 < n) :
    M a (pbwNextIndex c hc) = M (pbwNextIndex a ha) c := by
  have h₀ := hM a c
  have h₁ := hM (pbwNextIndex a ha) c
  have h₂ := hM a (pbwNextIndex c hc)
  have h₃ := hM (pbwNextIndex a ha) (pbwNextIndex c hc)
  simp only [pbwSkewPairing_eq, prefix_next] at h₀ h₁ h₂ h₃
  omega

/-- All the entries of a radical exponent on an antidiagonal are equal. -/
theorem pbwRadical_antidiagonal (M : Fin n → Fin n → ℤ)
    (hM : ∀ a c, pbwSkewPairing M a c = 0)
    (a c b d : Fin n) (hs : a.val + c.val = b.val + d.val) :
    M a c = M b d := by
  suffices haux : ∀ a c b d : Fin n, a.val + c.val = b.val + d.val →
      a.val ≤ b.val → M a c = M b d by
    rcases le_total a.val b.val with h | h
    · exact haux a c b d hs h
    · exact (haux b d a c hs.symm h).symm
  intro a c b d hsum hab
  induction hdist : (b.val - a.val) generalizing a c with
  | zero =>
    have ha : a = b := Fin.ext (by omega)
    have hc : c = d := Fin.ext (by omega)
    rw [ha, hc]
  | succ k ih =>
    have ha : a.val + 1 < n := by have := b.isLt; omega
    let predC : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
    have hc : predC.val + 1 < n := by
      change c.val - 1 + 1 < n
      have := c.isLt
      omega
    have hc' : pbwNextIndex predC hc = c := Fin.ext (by
      change c.val - 1 + 1 = c.val
      omega)
    have hstep := pbwRadical_step M hM a predC ha hc
    rw [hc'] at hstep
    rw [hstep]
    apply ih <;> dsimp [pbwNextIndex, predC] <;> omega

/-- The lower antidiagonals of a radical exponent vanish. -/
theorem pbwRadical_below_antidiagonal (M : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hM : ∀ a c, pbwSkewPairing M a c = 0)
    (a c : Fin (n + 1)) (hac : a.val + c.val < n) :
    M a c = 0 := by
  have hsym (i j : Fin (n + 1)) : M i j = M j i :=
    pbwRadical_antidiagonal M hM i j j i (Nat.add_comm ..)
  have hd (i : Fin (n + 1)) : pbwRowColDiff M i = 0 := by
    unfold pbwRowColDiff
    rw [← sub_self (a := ∑ j, M i j)]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (hsym i j).symm)
  have hp (i : Fin (n + 1)) : pbwPrefixSum (M 0) i = 0 := by
    have hz := hM 0 i
    have hb : pbwPrefixSum (fun b => M b i) 0 = 0 := by simp [pbwPrefixSum]
    rw [pbwSkewPairing_eq, hd, hd, hb] at hz
    omega
  let j : Fin (n + 1) := ⟨a.val + c.val, by omega⟩
  have hj : j.val + 1 < n + 1 := by dsimp [j]; omega
  have he := prefix_next (M 0) j hj
  rw [hp, hp, zero_add] at he
  exact (pbwRadical_antidiagonal M hM a c 0 j (by simp [j])).trans he.symm

/-- A radical exponent is determined by one entry of each antidiagonal in
the final column. -/
theorem pbwRadical_eq_last_column (M : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hM : ∀ a c, pbwSkewPairing M a c = 0) (a c : Fin (n + 1)) :
    M a c = if h : n ≤ a.val + c.val then
      M ⟨a.val + c.val - n, by have := a.isLt; have := c.isLt; omega⟩ (Fin.last n)
    else 0 := by
  split_ifs with h
  · exact pbwRadical_antidiagonal M hM _ _ _ _ (by change a.val + c.val = (a.val + c.val - n) + n; omega)
  · exact pbwRadical_below_antidiagonal M hM _ _ (by omega)


/-- The antidiagonal of the trailing principal block of size `k + 1`. -/
def pbwStripExponent (k i j : Fin (n + 1)) : ℕ :=
  if i.val + j.val + k.val = 2 * n then 1 else 0

/-- The coefficient of a strip is its exponent at the last column. -/
def pbwStripMultiplicity (M : Fin (n + 1) → Fin (n + 1) → ℕ) (k : Fin (n + 1)) : ℕ :=
  M (Fin.rev k) (Fin.last n)

theorem pbwStripExponent_last (k i : Fin (n + 1)) :
    pbwStripExponent k (Fin.rev i) (Fin.last n) = if k = i then 1 else 0 := by
  unfold pbwStripExponent
  rw [Fin.val_last, Fin.val_rev]
  have hi := i.isLt
  have he : n + 1 - (i.val + 1) + n + k.val = 2 * n ↔ k = i := by
    rw [← Fin.val_inj]
    omega
  simp only [he]

/-- The two indices of any nonzero strip entry lie in the corresponding trailing block. -/
theorem pbwStripExponent_bounds {k i j : Fin (n + 1)}
    (h : pbwStripExponent k i j ≠ 0) :
    n ≤ i.val + k.val ∧ n ≤ j.val + k.val := by
  have he : i.val + j.val + k.val = 2 * n := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- A nonnegative radical exponent is the sum of trailing antidiagonal strips. -/
theorem pbwRadical_nat_eq_sum_strips (M : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hM : ∀ a c, pbwSkewPairing (fun i j => (M i j : ℤ)) a c = 0)
    (a c : Fin (n + 1)) :
    M a c = ∑ k, pbwStripMultiplicity M k * pbwStripExponent k a c := by
  have ha := a.isLt
  have hc := c.isLt
  by_cases h : n ≤ a.val + c.val
  · let k : Fin (n + 1) := ⟨2 * n - (a.val + c.val), by omega⟩
    have hsum : a.val + c.val + k.val = 2 * n := by dsimp [k]; omega
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [pbwStripExponent, ite_eq_left hsum, mul_one, pbwStripMultiplicity]
      apply Int.ofNat.inj
      apply pbwRadical_antidiagonal _ hM
      rw [Fin.val_rev, Fin.val_last]
      have hk := k.isLt
      omega
    · intro j _ hj
      rw [pbwStripExponent, ite_eq_right, mul_zero]
      intro he
      apply hj
      exact Fin.ext (by omega)
  · have hz := pbwRadical_below_antidiagonal (fun i j => (M i j : ℤ)) hM a c (by omega)
    have hz' : M a c = 0 := Int.ofNat.inj hz
    rw [hz']
    symm
    apply Finset.sum_eq_zero
    intro k _
    have hk := k.isLt
    rw [pbwStripExponent, ite_eq_right (by omega), mul_zero]

theorem pbwStripExponent_symmetric (k a c : Fin (n + 1)) :
    pbwStripExponent k a c = pbwStripExponent k c a := by
  unfold pbwStripExponent
  rw [add_comm a.val c.val]

private theorem pbwPrefixSum_strip (k a c : Fin (n + 1)) :
    pbwPrefixSum (fun b => (pbwStripExponent k b c : ℤ)) a =
      if 2 * n < a.val + c.val + k.val then 1 else 0 := by
  have hk := k.isLt
  have ha := a.isLt
  have hc := c.isLt
  unfold pbwPrefixSum
  split_ifs with h
  · let b : Fin (n + 1) := ⟨2 * n - (c.val + k.val), by omega⟩
    have hba : b < a := by
      change 2 * n - (c.val + k.val) < a.val
      omega
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩)]
    · unfold pbwStripExponent
      rw [ite_eq_left (show b.val + c.val + k.val = 2 * n by dsimp [b]; omega)]
      rfl
    · intro b' _ hb'
      unfold pbwStripExponent
      rw [ite_eq_right (show ¬ _ by
        intro he
        exact hb' (Fin.ext (by dsimp [b]; omega)))]
      rfl
  · apply Finset.sum_eq_zero
    intro b hb
    have hb' : b.val < a.val := (Finset.mem_filter.mp hb).2
    unfold pbwStripExponent
    rw [ite_eq_right (by omega)]
    rfl

/-- Each trailing antidiagonal strip belongs to the radical of the skew form. -/
theorem pbwStripExponent_isRadical (k a c : Fin (n + 1)) :
    pbwSkewPairing (fun i j => (pbwStripExponent k i j : ℤ)) a c = 0 := by
  have hd (i : Fin (n + 1)) : pbwRowColDiff (fun i j => (pbwStripExponent k i j : ℤ)) i = 0 := by
    unfold pbwRowColDiff
    rw [← sub_self (a := ∑ j, (pbwStripExponent k i j : ℤ))]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => congrArg Int.ofNat (pbwStripExponent_symmetric k j i))
  have he : (fun b => (pbwStripExponent k a b : ℤ)) =
      fun b => (pbwStripExponent k b a : ℤ) := by
    funext b
    rw [pbwStripExponent_symmetric]
  rw [pbwSkewPairing_eq, hd, hd, he, pbwPrefixSum_strip, pbwPrefixSum_strip, add_comm c.val a.val]
  ring

/-- Evaluation in the last column extracts the unique strip multiplicities. -/
theorem pbwStripMultiplicity_unique (M : Fin (n + 1) → Fin (n + 1) → ℕ)
    (f : Fin (n + 1) → ℕ)
    (h : ∀ a c, M a c = ∑ k, f k * pbwStripExponent k a c) :
    f = pbwStripMultiplicity M := by
  funext j
  unfold pbwStripMultiplicity
  rw [h]
  simp only [pbwStripExponent_last, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem pbwStripExponent_row_sum (k i : Fin (n + 1)) :
    (∑ j, pbwStripExponent k i j) = if n ≤ i.val + k.val then 1 else 0 := by
  have hk := k.isLt
  have hi := i.isLt
  split_ifs with h
  · let j : Fin (n + 1) := ⟨2 * n - (i.val + k.val), by omega⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · unfold pbwStripExponent
      rw [ite_eq_left]
      dsimp [j]
      omega
    · intro j' _ hj'
      unfold pbwStripExponent
      rw [ite_eq_right]
      intro he
      apply hj'
      exact Fin.ext (by dsimp [j]; omega)
  · apply Finset.sum_eq_zero
    intro j _
    unfold pbwStripExponent
    have hj := j.isLt
    rw [ite_eq_right (by omega)]

/-- The strip of size `k + 1` has total word degree `k + 1`. -/
theorem pbwStripExponent_sum (k : Fin (n + 1)) :
    (∑ a, ∑ c, pbwStripExponent k a c) = k.val + 1 := by
  simp only [pbwStripExponent_row_sum]
  calc
    _ = ∑ a : Fin (n + 1), if a.val < k.val + 1 then 1 else 0 := by
      apply Fintype.sum_equiv Fin.revPerm
      intro a
      have ha := a.isLt
      have hp : n ≤ a.val + k.val ↔ (Fin.rev a).val < k.val + 1 := by
        rw [Fin.val_rev]
        omega
      simp only [Fin.revPerm_apply, hp]
    _ = k.val + 1 := by
      rw [← Finset.card_filter, Fin.card_filter_val_lt]
      exact min_eq_right (by have := k.isLt; omega)

/-- The exponent matrix of a product of trailing antidiagonal monomials. -/
def pbwStripCombination (f : Fin (n + 1) → ℕ) (a c : Fin (n + 1)) : ℕ :=
  ∑ k, f k * pbwStripExponent k a c

/-- The strip monomials commute to leading order with every generator. -/
theorem pbwStripCombination_isRadical (f : Fin (n + 1) → ℕ) (a c : Fin (n + 1)) :
    pbwSkewPairing (fun i j => (pbwStripCombination f i j : ℤ)) a c = 0 := by
  unfold pbwSkewPairing pbwStripCombination
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, (f k : ℤ) * pbwSkewPairing (fun i j => (pbwStripExponent k i j : ℤ)) a c := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pbwSkewPairing, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = 0 := by simp [pbwStripExponent_isRadical]

/-- Total degree of a strip combination. -/
theorem pbwStripCombination_degree (f : Fin (n + 1) → ℕ) :
    (∑ a, ∑ c, pbwStripCombination f a c) = ∑ k, f k * (k.val + 1) := by
  unfold pbwStripCombination
  calc
    (∑ a, ∑ c, ∑ k, f k * pbwStripExponent k a c) =
        ∑ a, ∑ k, ∑ c, f k * pbwStripExponent k a c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ c, f k * pbwStripExponent k a c := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [← Finset.mul_sum]
      rw [pbwStripExponent_sum]

/-- Total degree is the weighted sum of the radical strip multiplicities. -/
theorem pbwRadical_nat_degree (M : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hM : ∀ a c, pbwSkewPairing (fun i j => (M i j : ℤ)) a c = 0) :
    (∑ a, ∑ c, M a c) = ∑ k, pbwStripMultiplicity M k * (k.val + 1) := by
  simp_rw [pbwRadical_nat_eq_sum_strips M hM]
  exact pbwStripCombination_degree _

/-- Multiplicities of strips with total word degree `d`. -/
def PBWStripDegrees (n d : ℕ) :=
  {f : Fin (n + 1) → ℕ // ∑ k, f k * (k.val + 1) = d}

instance (n d : ℕ) : Finite (PBWStripDegrees n d) := by
  have hbound (f : PBWStripDegrees n d) (k : Fin (n + 1)) : f.val k < d + 1 := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (f.val j * (j.val + 1)))
      (Finset.mem_univ k)
    rw [f.property] at h
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (by omega)).trans h)
  apply Finite.of_injective (fun f : PBWStripDegrees n d => fun k => (⟨f.val k, hbound f k⟩ : Fin (d + 1)))
  intro f g h
  apply Subtype.ext
  funext k
  exact congrArg Fin.val (congrFun h k)

/-- Degree-preserving classification of the nonnegative radical exponents. -/
def pbwRadicalGradedEquiv (d : ℕ) :
    {M : Fin (n + 1) → Fin (n + 1) → ℕ //
      (∀ a c, pbwSkewPairing (fun i j => (M i j : ℤ)) a c = 0) ∧
        (∑ a, ∑ c, M a c) = d} ≃ PBWStripDegrees n d where
  toFun M := ⟨pbwStripMultiplicity M.val, (pbwRadical_nat_degree _ M.property.1).symm.trans M.property.2⟩
  invFun f := ⟨pbwStripCombination f.val, pbwStripCombination_isRadical f.val,
    (pbwStripCombination_degree f.val).trans f.property⟩
  left_inv M := by
    apply Subtype.ext
    funext a c
    exact (pbwRadical_nat_eq_sum_strips _ M.property.1 a c).symm
  right_inv f := Subtype.ext (pbwStripMultiplicity_unique _ f.val (fun _ _ => rfl)).symm

end Fin

end QuantumCharacteristicIdentities.StandardPBW
