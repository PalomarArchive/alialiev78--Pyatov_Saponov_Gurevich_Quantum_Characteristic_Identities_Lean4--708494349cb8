module

public import QuantumCharacteristicIdentities.StandardPBWCenterLattice
public import QuantumCharacteristicIdentities.StandardPBWLeading
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-! # The ordered words of trailing antidiagonals -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped BigOperators

variable {n : ℕ}

/-- Enumerate the antidiagonal of the trailing block of size `k + 1`
in increasing row order. -/
def pbwAntidiagonalEntry (k : Fin (n + 1)) (i : Fin (k.val + 1)) :
    Lex (Fin (n + 1) × Fin (n + 1)) :=
  toLex (⟨n - k.val + i.val, by have := i.isLt; have := k.isLt; omega⟩,
    ⟨n - i.val, by omega⟩)

theorem pbwAntidiagonalEntry_strictMono (k : Fin (n + 1)) :
    StrictMono (pbwAntidiagonalEntry k) := by
  intro i j hij
  apply Prod.Lex.toLex_lt_toLex.mpr
  apply Or.inl
  change n - k.val + i.val < n - k.val + j.val
  exact Nat.add_lt_add_left hij _

/-- The standard ordered word of the antidiagonal of the trailing block. -/
def pbwAntidiagonalWord (k : Fin (n + 1)) : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1))) :=
  ⟨List.ofFn (pbwAntidiagonalEntry k),
    List.pairwise_ofFn.mpr fun _ _ h => (pbwAntidiagonalEntry_strictMono k h).le⟩

@[simp] theorem pbwAntidiagonalWord_length (k : Fin (n + 1)) :
    (pbwAntidiagonalWord k).val.length = k.val + 1 := List.length_ofFn

theorem pbwAntidiagonalWord_nodup (k : Fin (n + 1)) :
    (pbwAntidiagonalWord k).val.Nodup :=
  List.nodup_ofFn.mpr (pbwAntidiagonalEntry_strictMono k).injective

theorem mem_pbwAntidiagonalWord_iff (k a b : Fin (n + 1)) :
    toLex (a,b) ∈ (pbwAntidiagonalWord k).val ↔ a.val + b.val + k.val = 2*n := by
  change toLex (a,b) ∈ List.ofFn (pbwAntidiagonalEntry k) ↔ _
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    have ha : n - k.val + i.val = a.val := congrArg (fun z => (ofLex z).1.val) hi
    have hb : n - i.val = b.val := congrArg (fun z => (ofLex z).2.val) hi
    have := k.isLt
    have := i.isLt
    omega
  · intro h
    have ha := a.isLt
    have hb := b.isLt
    have hk := k.isLt
    let i : Fin (k.val + 1) := ⟨a.val - (n - k.val), by omega⟩
    refine ⟨i, ?_⟩
    unfold pbwAntidiagonalEntry
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> dsimp only [i] <;> omega

@[simp] theorem pbwAntidiagonalWord_count (k a b : Fin (n + 1)) :
    (pbwAntidiagonalWord k).val.count (toLex (a,b)) = pbwStripExponent k a b := by
  unfold pbwStripExponent
  split_ifs with h
  · exact List.count_eq_one_of_mem (pbwAntidiagonalWord_nodup k)
      ((mem_pbwAntidiagonalWord_iff k a b).mpr h)
  · exact List.count_eq_zero.mpr (fun ha => h ((mem_pbwAntidiagonalWord_iff k a b).mp ha))

/-- The word of a strip lies wholly in the trailing block of that size. -/
theorem pbwAntidiagonalWord_trailing {k a b : Fin (n + 1)}
    (h : toLex (a,b) ∈ (pbwAntidiagonalWord k).val) :
    n ≤ a.val + k.val ∧ n ≤ b.val + k.val := by
  apply pbwStripExponent_bounds
  unfold pbwStripExponent
  rw [ite_eq_left ((mem_pbwAntidiagonalWord_iff k a b).mp h)]
  exact Nat.one_ne_zero

/-- Summing the entry multiplicities recovers the length of the word. -/
theorem pbwWordCount_sum (w : List (Lex (Fin (n + 1) × Fin (n + 1)))) :
    (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), w.count (toLex (a,b))) = w.length := by
  rw [← Fintype.sum_prod_type (fun a : Fin (n + 1) × Fin (n + 1) => w.count (toLex a))]
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih, List.length_cons]
    have h (b : Fin (n + 1) × Fin (n + 1)) : i = toLex b ↔ ofLex i = b := by
      constructor
      · intro h
        exact congrArg ofLex h
      · intro h
        exact ofLex.injective h
    simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- An ordered word is determined by its individual entry multiplicities. -/
theorem pbwOrderedWord_eq_of_counts
    {v w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1)))}
    (h : ∀ a b : Fin (n + 1), v.val.count (toLex (a,b)) = w.val.count (toLex (a,b))) : v = w := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) v.prop w.prop
  apply List.perm_iff_count.mpr
  intro i
  simpa using h (ofLex i).1 (ofLex i).2

/-- A radical exponent profile of degree `k + 1` meeting the complement
of the trailing block of size `k` is precisely the strip of size `k + 1`. -/
theorem pbwRadical_nat_eq_strip_of_outside_trailing (M : Fin (n + 1) → Fin (n + 1) → ℕ)
    (hM : ∀ a b, pbwSkewPairing (fun i j => (M i j : ℤ)) a b = 0)
    (k : Fin (n + 1)) (hdeg : (∑ a, ∑ b, M a b) = k.val + 1)
    (hout : ∃ a b, M a b ≠ 0 ∧ (a.val + k.val ≤ n ∨ b.val + k.val ≤ n)) :
    ∀ a b, M a b = pbwStripExponent k a b := by
  classical
  let f := pbwStripMultiplicity M
  have hs : (∑ j, f j * (j.val + 1)) = k.val + 1 := (pbwRadical_nat_degree _ hM).symm.trans hdeg
  have hterm (j : Fin (n + 1)) : f j * (j.val + 1) ≤ k.val + 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (f i * (i.val + 1))) (Finset.mem_univ j)
  obtain ⟨a, b, hn, hbound⟩ := hout
  rw [pbwRadical_nat_eq_sum_strips _ hM a b] at hn
  obtain ⟨j, hp⟩ : ∃ j, f j * pbwStripExponent j a b ≠ 0 := by
    by_contra! h
    apply hn
    exact Finset.sum_eq_zero fun j _ => h j
  have hf : 0 < f j := Nat.pos_of_ne_zero fun h => hp (by rw [h, zero_mul])
  have hj := pbwStripExponent_bounds (fun h => hp (by rw [h, mul_zero]))
  have hu : k.val ≤ j.val := by rcases hbound with h | h <;> omega
  have ht : j.val + 1 ≤ f j * (j.val + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (j.val + 1) (show 1 ≤ f j from hf)
  have hl : j.val + 1 ≤ k.val + 1 := ht.trans (hterm j)
  have hjk : j = k := Fin.ext (by omega)
  subst j
  have hfk : f k = 1 := by
    have hle : f k ≤ 1 := by
      by_contra! hn
      have hb := Nat.mul_lt_mul_of_pos_right hn (Nat.succ_pos k.val)
      rw [one_mul] at hb
      exact (not_lt_of_ge (hterm k)) hb
    omega
  have hrest : (∑ j ∈ Finset.univ.erase k, f j * (j.val + 1)) = 0 := by
    have h := Finset.sum_erase_add Finset.univ (fun j : Fin (n + 1) => f j * (j.val + 1))
      (Finset.mem_univ k)
    rw [hs, hfk, one_mul] at h
    omega
  have hfother (j : Fin (n + 1)) (hj : j ≠ k) : f j = 0 := by
    have hb := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ.erase k) => Nat.zero_le (f i * (i.val + 1)))
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    rw [hrest] at hb
    exact (mul_eq_zero.mp (Nat.le_zero.mp hb)).resolve_right (Nat.succ_ne_zero _)
  intro i j
  rw [pbwRadical_nat_eq_sum_strips _ hM i j, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [show pbwStripMultiplicity M k = f k from rfl, hfk, one_mul]
  · intro l _ hl
    rw [show pbwStripMultiplicity M l = f l from rfl, hfother l hl, zero_mul]

/-- The same radical characterization, expressed in ordered PBW words. -/
theorem pbwOrderedWord_eq_antidiagonal_of_outside_trailing
    (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1))))
    (hw : ∀ a b, pbwSkewPairing (fun i j => (w.val.count (toLex (i,j)) : ℤ)) a b = 0)
    (k : Fin (n + 1)) (hdeg : w.val.length = k.val + 1)
    (hout : ∃ a b, toLex (a,b) ∈ w.val ∧ (a.val + k.val ≤ n ∨ b.val + k.val ≤ n)) :
    w = pbwAntidiagonalWord k := by
  apply pbwOrderedWord_eq_of_counts
  intro a b
  rw [pbwAntidiagonalWord_count]
  obtain ⟨i, j, hij, hb⟩ := hout
  exact pbwRadical_nat_eq_strip_of_outside_trailing _ hw k ((pbwWordCount_sum w.val).trans hdeg)
    ⟨i, j, fun hz => (List.count_eq_zero.mp hz) hij, hb⟩ a b

end QuantumCharacteristicIdentities.StandardPBW
