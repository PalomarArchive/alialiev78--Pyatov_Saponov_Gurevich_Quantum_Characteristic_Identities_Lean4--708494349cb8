module

public import QuantumCharacteristicIdentities.StandardPBWRelations
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted straightening of the standard reflection equation -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped BigOperators

/-- Weight of an entry in the filtration that removes the off-diagonal terms
from the quadratic reflection equations. -/
def entryWeight {N : ℕ} (a : Fin N × Fin N) : ℕ :=
  N * (a.1.val + a.2.val) - a.1.val * a.2.val + 1

/-- The sign of the increase from `a` to `b`. -/
def indexSign {N : ℕ} (a b : Fin N) : ℤ := if a < b then 1 else if b < a then -1 else 0

/-- The exponent of the leading commutation scalar when the second entry
is moved past the first entry. -/
def weightedSkewExponent {N : ℕ} (x y : Fin N × Fin N) : ℤ :=
  (if y.1 = x.2 then 1 else 0) - (if x.1 = y.2 then 1 else 0) +
  (if x.1 = y.1 then indexSign x.2 y.2 else 0) -
  (if x.2 = y.2 then indexSign x.1 y.1 else 0)

theorem entryWeight_pos {N : ℕ} (a : Fin N × Fin N) : 0 < entryWeight a :=
  Nat.succ_pos _


theorem indexSign_swap {N : ℕ} (a b : Fin N) : indexSign b a = -indexSign a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [indexSign, h, h.not_gt]
  · simp [indexSign]
  · simp [indexSign, h, h.not_gt]

theorem weightedSkewExponent_swap {N : ℕ} (x y : Fin N × Fin N) :
    weightedSkewExponent y x = -weightedSkewExponent x y := by
  have hr : (if y.1 = x.1 then indexSign y.2 x.2 else 0) =
      -(if x.1 = y.1 then indexSign x.2 y.2 else 0) := by
    rw [indexSign_swap x.2 y.2]
    by_cases h : x.1 = y.1 <;> simp [h, eq_comm (a := y.1)]
  have hc : (if y.2 = x.2 then indexSign y.1 x.1 else 0) =
      -(if x.2 = y.2 then indexSign x.1 y.1 else 0) := by
    rw [indexSign_swap x.1 y.1]
    by_cases h : x.2 = y.2 <;> simp [h, eq_comm (a := y.2)]
  unfold weightedSkewExponent
  rw [hr, hc]
  ring

@[simp] theorem weightedSkewExponent_self {N : ℕ} (x : Fin N × Fin N) :
    weightedSkewExponent x x = 0 := by
  have h := weightedSkewExponent_swap x x
  omega

private theorem entryWeight_cast {N : ℕ} (a b : Fin N) :
    (entryWeight (a,b) : ℤ) = (N : ℤ) * (a.val + b.val) - a.val * b.val + 1 := by
  have h : a.val * b.val ≤ N * (a.val + b.val) :=
    (Nat.mul_le_mul_right _ a.isLt.le).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  simp [entryWeight, Nat.cast_sub h]

private theorem entryWeight_row_lt {N : ℕ} {a b : Fin N} (c : Fin N) (h : a < b) :
    entryWeight (a,c) < entryWeight (b,c) := by
  have hr : (0 : ℤ) < (b.val : ℤ) - a.val := by
    have hh : a.val < b.val := h
    omega
  have hc : (0 : ℤ) < (N : ℤ) - c.val := by
    have := c.isLt
    omega
  have hh := mul_pos hr hc
  have ht : (entryWeight (a,c) : ℤ) < (entryWeight (b,c) : ℤ) := by
    rw [entryWeight_cast, entryWeight_cast]
    nlinarith only [hh]
  exact_mod_cast ht

private theorem entryWeight_col_lt {N : ℕ} (a : Fin N) {b c : Fin N} (h : b < c) :
    entryWeight (a,b) < entryWeight (a,c) := by
  have he (i j : Fin N) : entryWeight (i,j) = entryWeight (j,i) := by
    simp [entryWeight, add_comm, mul_comm i.val j.val]
  rw [he a b, he a c]
  exact entryWeight_row_lt a h

private theorem entryWeight_cross_lt {N : ℕ} {a b c d : Fin N} (h : a < b) (h' : d < c) :
    entryWeight (a,d) + entryWeight (b,c) < entryWeight (a,c) + entryWeight (b,d) := by
  have hr : (0 : ℤ) < (b.val : ℤ) - a.val := by
    have hh : a.val < b.val := h
    omega
  have hc : (0 : ℤ) < (c.val : ℤ) - d.val := by
    have hh : d.val < c.val := h'
    omega
  have hp := mul_pos hr hc
  have ht : (entryWeight (a,d) : ℤ) + entryWeight (b,c) <
      (entryWeight (a,c) : ℤ) + entryWeight (b,d) := by
    simp only [entryWeight_cast]
    nlinarith only [hp]
  exact_mod_cast ht

private theorem entryWeight_lower_lt {N : ℕ} (a c : Fin N) {x b : Fin N} (h : x < b) :
    entryWeight (a,x) + entryWeight (x,c) < entryWeight (a,b) + entryWeight (b,c) :=
  Nat.add_lt_add (entryWeight_col_lt a h) (entryWeight_row_lt c h)

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {N : ℕ}

/-- Span of quadratic products below a given weight. -/
def lowerWeightProducts (L : Matrix (Fin N) (Fin N) A) (w : ℕ) : Submodule K A :=
  Submodule.span K {z | ∃ x y : Fin N × Fin N,
    entryWeight x + entryWeight y < w ∧ z = L x.1 x.2 * L y.1 y.2}

private theorem lowerWeightProducts_mul (L : Matrix (Fin N) (Fin N) A)
    {a b c d : Fin N} {w : ℕ} (h : entryWeight (a,b) + entryWeight (c,d) < w) :
    L a b * L c d ∈ lowerWeightProducts (K := K) L w :=
  Submodule.subset_span ⟨(a,b), (c,d), h, rfl⟩

private theorem lowerWeightProducts_lower (L : Matrix (Fin N) (Fin N) A)
    {a b c : Fin N} {w : ℕ} (h : entryWeight (a,b) + entryWeight (b,c) ≤ w) :
    lowerProduct L a b c ∈ lowerWeightProducts (K := K) L w := by
  apply Submodule.sum_mem
  intro x hx
  exact lowerWeightProducts_mul L <| (entryWeight_lower_lt a c (Finset.mem_filter.mp hx).2).trans_le h

private theorem unitSwapWeight_eq_zpow (q : Kˣ) (a b : Fin N) :
    unitSwapWeight q a b = (↑(q ^ (if a = b then (1 : ℤ) else 0)) : K) := by
  by_cases h : a = b <;> simp [unitSwapWeight, h]

private theorem pow_smul_add {M : Type*} [AddCommGroup M] [Module K M] (q : Kˣ)
    (i j : ℤ) (x : M) :
    (↑(q ^ i) : K) • (↑(q ^ j) : K) • x = (↑(q ^ (i+j)) : K) • x := by
  rw [smul_smul, zpow_add, Units.val_mul]

private theorem pow_smul_cancel {M : Type*} [AddCommGroup M] [Module K M] (q : Kˣ)
    (i j : ℤ) {x y : M} (h : (↑(q ^ i) : K) • x = (↑(q ^ j) : K) • y) :
    x = (↑(q ^ (j - i)) : K) • y := by
  have e := congrArg ((↑(q ^ (-i)) : K) • ·) h
  rw [pow_smul_add, pow_smul_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul] at e
  rwa [sub_eq_add_neg, add_comm j (-i)]

/-- In the ordered straightening relation, only the reordered product remains
at the weight of the original quadratic product. -/
theorem unit_weighted_entry_straighten (q : Kˣ)
    (L : Matrix (Fin N) (Fin N) A) (hL : Reflection.Satisfies (unitBraid q) L)
    {a b c d : Fin N} (hlt : toLex (a,c) < toLex (b,d)) :
    L b d * L a c - (↑(q ^ weightedSkewExponent (a,c) (b,d)) : K) • (L a c * L b d) ∈
      lowerWeightProducts (K := K) L (entryWeight (a,c) + entryWeight (b,d)) := by
  let w := entryWeight (a,c) + entryWeight (b,d)
  let P := lowerWeightProducts (K := K) L w
  let f := P.mkQ
  change _ ∈ P
  rw [← Submodule.Quotient.mk_eq_zero]
  change f _ = 0
  rw [map_sub, map_smul, sub_eq_zero]
  have fzero {z : A} (hz : z ∈ P) : f z = 0 := (Submodule.Quotient.mk_eq_zero P).mpr hz
  have hLZ : f (if a = d then unitDelta q • lowerProduct L b a c else 0) = 0 := by
    split
    · rename_i had
      apply fzero
      apply P.smul_mem
      apply lowerWeightProducts_lower
      simp [w, had, add_comm]
    · exact map_zero _
  have hRZ : f (if b = c then unitDelta q • lowerProduct L a b d else 0) = 0 := by
    split
    · rename_i hbc
      apply fzero
      apply P.smul_mem
      apply lowerWeightProducts_lower
      simp [w, hbc]
    · exact map_zero _
  have hMZ (hba : a < b) (hdc : d ≤ c) :
      f (if b = d then unitDelta q • lowerProduct L a b c else 0) = 0 := by
    split
    · rename_i hbd
      apply fzero
      apply P.smul_mem
      apply lowerWeightProducts_lower
      rcases hdc.eq_or_lt with h | h
      · simp [w, hbd, h]
      · exact (by rw [hbd] : entryWeight (a,b) + entryWeight (b,c) =
          entryWeight (a,d) + entryWeight (b,c)) |>.le.trans (entryWeight_cross_lt hba h).le
    · exact map_zero _
  have he := congrArg f (unit_entry_relation q L hL a b c d)
  simp only [map_add, map_smul, hLZ, hRZ, add_zero] at he
  rcases Prod.Lex.toLex_lt_toLex.mp hlt with hab | ⟨hab,hcd⟩
  · change a < b at hab
    rcases lt_trichotomy c d with hcd | hcd | hdc
    · have he' := he
      simp only [unitSwapWeight_eq_zpow, unitDiagWeight, hab, hcd, hab.ne, hcd.ne,
        ite_false, ite_true, zpow_zero, Units.val_one, one_smul] at he'
      have hs := pow_smul_cancel q (if a = d then 1 else 0) (if b = c then 1 else 0)
        (add_right_cancel he')
      simpa only [weightedSkewExponent, hab, hab.ne, hcd.ne, indexSign, ite_false, sub_zero, add_zero] using hs
    · subst d
      rw [hMZ hab le_rfl, add_zero] at he
      simp only [unitSwapWeight, unitDiagWeight, hab, hab.ne, lt_irrefl, ite_true, ite_false,
        one_smul, zero_smul, add_zero] at he
      have hm : (unitSwapWeight q a c) • f (L b c * L a c) =
          (↑q⁻¹ : K) • (unitSwapWeight q b c • f (L a c * L b c)) := by
        simp only [unitSwapWeight] at he ⊢
        rw [← show ((q : K) - unitDelta q) = (↑q⁻¹ : K) by rw [unitDelta, sub_sub_cancel],
          sub_smul, ← he, add_sub_cancel_right]
      simp only [unitSwapWeight_eq_zpow, ← zpow_neg_one, pow_smul_add] at hm
      have hs := pow_smul_cancel q (if a = c then 1 else 0) (-1 + (if b = c then 1 else 0)) hm
      have hk : weightedSkewExponent (a,c) (b,c) =
          (-1 + (if b = c then (1 : ℤ) else 0)) - (if a = c then 1 else 0) := by
        simp only [weightedSkewExponent, hab, hab.ne, ite_true, ite_false, add_zero, indexSign]
        omega
      rw [hk]
      exact hs
    · have hcross : f (L a d * L b c) = 0 :=
        fzero (lowerWeightProducts_mul L (entryWeight_cross_lt hab hdc))
      rw [hMZ hab hdc.le, hcross, smul_zero, add_zero, smul_zero, add_zero] at he
      simp only [unitSwapWeight_eq_zpow, unitDiagWeight, hdc.not_gt, hab.ne, hdc.ne',
        ite_false, zpow_zero, Units.val_one, one_smul, zero_smul, add_zero] at he
      have hs := pow_smul_cancel q (if a = d then 1 else 0) (if b = c then 1 else 0) he
      simpa only [weightedSkewExponent, hab, hab.ne, hdc.ne', indexSign, ite_false, sub_zero, add_zero] using hs
  · change a = b at hab
    change c < d at hcd
    subst b
    let x := unitSwapWeight q a d • f (L a d * L a c)
    let y := unitSwapWeight q a c • f (L a c * L a d)
    have he' : (q : K) • x = y + unitDelta q • x := by
      simpa only [x, y, unitDiagWeight, unitSwapWeight, lt_irrefl, hcd, hcd.ne, ite_true, ite_false,
        zero_smul, add_zero, one_smul, hLZ] using he
    have hw : (↑q⁻¹ : K) • x = y := by
      rw [← show ((q : K) - unitDelta q) = (↑q⁻¹ : K) by rw [unitDelta, sub_sub_cancel],
        sub_smul, he', add_sub_cancel_right]
    dsimp only [x, y] at hw
    simp only [unitSwapWeight_eq_zpow, ← zpow_neg_one, pow_smul_add] at hw
    have hs := pow_smul_cancel q (-1 + (if a = d then 1 else 0)) (if a = c then 1 else 0) hw
    have hk : weightedSkewExponent (a,c) (a,d) =
        (if a = c then (1 : ℤ) else 0) - (-1 + (if a = d then 1 else 0)) := by
      simp only [weightedSkewExponent, hcd, hcd.ne, indexSign, ite_true, ite_false, sub_zero]
      omega
    rw [hk]
    exact hs

/-- A pair of entries commutes modulo terms of strictly smaller weight, up to
a specified power of the quantum parameter. -/
theorem unit_weighted_entry_commute (q : Kˣ)
    (L : Matrix (Fin N) (Fin N) A) (hL : Reflection.Satisfies (unitBraid q) L)
    (a b : Fin N × Fin N) :
    L a.1 a.2 * L b.1 b.2 - (↑(q ^ weightedSkewExponent b a) : K) • (L b.1 b.2 * L a.1 a.2) ∈
      lowerWeightProducts (K := K) L (entryWeight a + entryWeight b) := by
  rcases lt_trichotomy (toLex a) (toLex b) with h | h | h
  · let r : Kˣ := q ^ weightedSkewExponent a b
    let P := lowerWeightProducts (K := K) L (entryWeight a + entryWeight b)
    have he : L b.1 b.2 * L a.1 a.2 - (r : K) • (L a.1 a.2 * L b.1 b.2) ∈ P :=
      unit_weighted_entry_straighten q L hL h
    have hs := P.neg_mem (P.smul_mem (↑r⁻¹ : K) he)
    rw [smul_sub, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, neg_sub] at hs
    simpa only [P, r, weightedSkewExponent_swap a b, zpow_neg] using hs
  · obtain rfl := toLex.injective h
    simp
  · simpa only [Nat.add_comm (entryWeight b)] using unit_weighted_entry_straighten q L hL h

end QuantumCharacteristicIdentities.StandardPBW
