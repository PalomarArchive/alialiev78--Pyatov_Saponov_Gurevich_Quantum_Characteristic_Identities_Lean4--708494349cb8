module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.ByContra

/-! # Subtracting highest-weight terms in a fixed basis -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Module

variable {K A J : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- Weight of the highest nonzero coordinates. -/
noncomputable def basisWeight (b : Basis J K A) (wt : J → ℕ) (x : A) : ℕ :=
  (b.repr x).support.sup wt

theorem weight_le_basisWeight (b : Basis J K A) (wt : J → ℕ) {x : A} {i : J}
    (hi : b.repr x i ≠ 0) : wt i ≤ basisWeight b wt x :=
  Finset.le_sup (Finsupp.mem_support_iff.mpr hi)

/-- The entire highest-weight part is a nonzero multiple of the specified basis vector. -/
def HasPureLeading (b : Basis J K A) (wt : J → ℕ) (x : A) (i : J) : Prop :=
  b.repr x i ≠ 0 ∧ ∀ j, wt i ≤ wt j → j ≠ i → b.repr x j = 0

theorem HasPureLeading.weight_eq {b : Basis J K A} {wt : J → ℕ} {x : A} {i : J}
    (hx : HasPureLeading b wt x i) : basisWeight b wt x = wt i := by
  apply le_antisymm _ (weight_le_basisWeight b wt hx.1)
  apply Finset.sup_le
  intro j hj
  by_contra! hd
  exact (Finsupp.mem_support_iff.mp hj) (hx.2 j hd.le (fun h => by rw [h] at hd; exact lt_irrefl _ hd))

theorem hasPureLeading_basis (b : Basis J K A) (wt : J → ℕ) (i : J) :
    HasPureLeading b wt (b i) i := by
  classical
  constructor
  · simp
  · intro j _ hj
    simp [Basis.repr_self, Ne.symm hj]

theorem repr_eq_zero_of_basisWeight_lt {b : Basis J K A} {wt : J → ℕ} {x : A} {i : J}
    (h : basisWeight b wt x < wt i) : b.repr x i = 0 := by
  by_contra! hne
  exact h.not_ge (weight_le_basisWeight b wt hne)

theorem exists_top_basis_index (b : Basis J K A) (wt : J → ℕ) {x : A} (hx : x ≠ 0) :
    ∃ i, b.repr x i ≠ 0 ∧ wt i = basisWeight b wt x := by
  have hs : (b.repr x).support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hx (b.repr.injective (h.trans (map_zero _).symm)))
  obtain ⟨i, hi, hwt⟩ := Finset.exists_mem_eq_sup _ hs wt
  exact ⟨i, Finsupp.mem_support_iff.mp hi, hwt.symm⟩

theorem HasPureLeading.weight_lt_of_ne {b : Basis J K A} {wt : J → ℕ} {x : A} {i j : J}
    (h : HasPureLeading b wt x i) (hne : j ≠ i) (hj : b.repr x j ≠ 0) : wt j < wt i := by
  exact lt_of_not_ge fun hw => hj (h.2 j hw hne)

/-- If all maximal-weight coordinates of a submodule admit pure leading lifts
inside a smaller submodule, the two submodules coincide. -/
theorem eq_of_pureLeading_lifts (b : Basis J K A) (wt : J → ℕ) (S Z : Submodule K A)
    (hSZ : S ≤ Z)
    (hlift : ∀ x ∈ Z, ∀ i, b.repr x i ≠ 0 → wt i = basisWeight b wt x →
      ∃ y ∈ S, HasPureLeading b wt y i) : S = Z := by
  classical
  apply le_antisymm hSZ
  intro x hx
  induction hd : basisWeight b wt x using Nat.strong_induction_on generalizing x with
  | h d ih =>
    let t := (b.repr x).support.filter (fun i => wt i = d)
    have lift (i : t) : ∃ y ∈ S, HasPureLeading b wt y i := by
      have hi := Finset.mem_filter.mp i.2
      exact hlift x hx i (Finsupp.mem_support_iff.mp hi.1) (hi.2.trans hd.symm)
    choose y hyS hy using lift
    let term (i : t) := (b.repr x i / b.repr (y i) i) • y i
    let a := ∑ i : t, term i
    have ha : a ∈ S := Submodule.sum_mem _ (fun i _ => S.smul_mem _ (hyS i))
    have hterm (i : t) (j : J) (hj : d ≤ wt j) (hne : j ≠ i) : b.repr (term i) j = 0 := by
      have hi := (Finset.mem_filter.mp i.2).2
      simp [term, hy i |>.2 j (hi ▸ hj) hne]
    have hagree (j : J) (hj : d ≤ wt j) : b.repr a j = b.repr x j := by
      simp only [a, map_sum, Finsupp.finsetSum_apply]
      by_cases hmem : j ∈ t
      · let i : t := ⟨j, hmem⟩
        rw [Finset.sum_eq_single i]
        · change b.repr (term i) i = b.repr x i
          simp [term, div_mul_cancel₀ _ (hy i).1]
        · intro k _ hki
          exact hterm k j hj (fun hjk => hki (Subtype.ext hjk.symm))
        · simp
      · have hz : b.repr x j = 0 := by
          by_contra! hne
          have hwj := weight_le_basisWeight b wt hne
          apply hmem
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, le_antisymm (hwj.trans_eq hd) hj⟩
        rw [hz]
        apply Finset.sum_eq_zero
        intro i _
        exact hterm i j hj (fun h => hmem (h ▸ i.2))
    let r := x - a
    have hr : r ∈ Z := Z.sub_mem hx (hSZ ha)
    have hrbelow (j : J) (hj : d ≤ wt j) : b.repr r j = 0 := by
      simp [r, hagree j hj]
    have hrS : r ∈ S := by
      by_cases hrz : r = 0
      · rw [hrz]
        exact S.zero_mem
      · have hdpos : 0 < d := by
          apply Nat.pos_of_ne_zero
          intro hd0
          apply hrz
          apply b.repr.injective
          ext j
          simp only [map_zero, Finsupp.zero_apply]
          exact hrbelow j (hd0 ▸ Nat.zero_le _)
        apply ih (basisWeight b wt r) _ hr rfl
        exact (Finset.sup_lt_iff hdpos).mpr fun j hj =>
          lt_of_not_ge fun h => (Finsupp.mem_support_iff.mp hj) (hrbelow j h)
    have hs := S.add_mem hrS ha
    rwa [show r + a = x from sub_add_cancel _ _] at hs

section Multiplication

variable {B : Type*} [Ring B] [Algebra K B]

/-- Multiplication in basis coordinates. -/
theorem basis_repr_mul (b : Basis J K B) (x y : B) (k : J) :
    b.repr (x * y) k = ∑ i ∈ (b.repr x).support, ∑ j ∈ (b.repr y).support,
      (b.repr x i * b.repr y j) * b.repr (b i * b j) k := by
  have h := LinearMap.sum_repr_mul_repr_mul b b (B := LinearMap.mul K B) x y
  change (b.repr x).sum (fun i a => (b.repr y).sum fun j c => a • c • (b i * b j)) = x * y at h
  rw [← h]
  simp only [Finsupp.sum, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, mul_assoc]

/-- Two elements with a single leading monomial multiply with the same leading
monomial as their basis terms. -/
theorem hasPureLeading_mul (b : Basis J K B) (wt : J → ℕ) (merge : J → J → J)
    (hwt : ∀ i j, wt (merge i j) = wt i + wt j)
    (hprod : ∀ i j, HasPureLeading b wt (b i * b j) (merge i j))
    {x y : B} {i j : J} (hx : HasPureLeading b wt x i) (hy : HasPureLeading b wt y j) :
    HasPureLeading b wt (x * y) (merge i j) := by
  classical
  have hei (p : J) (hp : p ∈ (b.repr x).support) : wt p ≤ wt i :=
    (weight_le_basisWeight b wt (Finsupp.mem_support_iff.mp hp)).trans_eq hx.weight_eq
  have hej (s : J) (hs : s ∈ (b.repr y).support) : wt s ≤ wt j :=
    (weight_le_basisWeight b wt (Finsupp.mem_support_iff.mp hs)).trans_eq hy.weight_eq
  have hmain (k : J) (hk : wt (merge i j) ≤ wt k) :
      b.repr (x * y) k = (b.repr x i * b.repr y j) * b.repr (b i * b j) k := by
    rw [hwt] at hk
    rw [basis_repr_mul]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · intro s hs hne
        have hlt := hy.weight_lt_of_ne hne (Finsupp.mem_support_iff.mp hs)
        have hzero : b.repr (b i * b s) k = 0 := by
          apply repr_eq_zero_of_basisWeight_lt
          rw [(hprod i s).weight_eq, hwt]
          omega
        rw [hzero, mul_zero]
      · intro hd
        exact (hd (Finsupp.mem_support_iff.mpr hy.1)).elim
    · intro p hp hne
      apply Finset.sum_eq_zero
      intro s hs
      have hlt := hx.weight_lt_of_ne hne (Finsupp.mem_support_iff.mp hp)
      have hsle := hej s hs
      have hzero : b.repr (b p * b s) k = 0 := by
        apply repr_eq_zero_of_basisWeight_lt
        rw [(hprod p s).weight_eq, hwt]
        omega
      rw [hzero, mul_zero]
    · intro hd
      exact (hd (Finsupp.mem_support_iff.mpr hx.1)).elim
  refine ⟨?_, ?_⟩
  · rw [hmain (merge i j) le_rfl]
    exact mul_ne_zero (mul_ne_zero hx.1 hy.1) (hprod i j).1
  · intro k hk hne
    rw [hmain k hk, (hprod i j).2 k hk hne, mul_zero]

/-- Exponents of pure leading terms represented in a subalgebra form an additive submonoid. -/
def pureLeadingExponents {E : Type*} [AddMonoid E] (b : Basis J K B) (wt : J → ℕ)
    (merge : J → J → J) (ex : J → E) (S : Subalgebra K B)
    (empty : J) (he : ex empty = 0) (h1 : HasPureLeading b wt 1 empty)
    (hadd : ∀ i j, ex (merge i j) = ex i + ex j)
    (hwt : ∀ i j, wt (merge i j) = wt i + wt j)
    (hprod : ∀ i j, HasPureLeading b wt (b i * b j) (merge i j)) : AddSubmonoid E where
  carrier := {e | ∃ x ∈ S, ∃ i, HasPureLeading b wt x i ∧ ex i = e}
  zero_mem' := ⟨1, S.one_mem, empty, h1, he⟩
  add_mem' := by
    rintro a b' ⟨x, hx, i, hi, hai⟩ ⟨y, hy, j, hj, hbj⟩
    exact ⟨x * y, S.mul_mem hx hy, merge i j,
      hasPureLeading_mul b wt merge hwt hprod hi hj, (hadd i j).trans (congrArg₂ (· + ·) hai hbj)⟩

/-- An element with one leading monomial is left regular if multiplying
indices by its leading index is injective. -/
theorem mul_left_injective_of_hasPureLeading (b : Basis J K B) (wt : J → ℕ) (merge : J → J → J)
    (hwt : ∀ i j, wt (merge i j) = wt i + wt j)
    (hprod : ∀ i j, HasPureLeading b wt (b i * b j) (merge i j))
    {a : B} {i : J} (ha : HasPureLeading b wt a i)
    (hinj : Function.Injective (merge i)) : Function.Injective fun x : B => a * x := by
  classical
  have hker (x : B) (hx : a * x = 0) : x = 0 := by
    by_contra! hxne
    obtain ⟨j, hj, hjwt⟩ := exists_top_basis_index b wt hxne
    let k := merge i j
    have hcoord : b.repr (a * x) k =
        (b.repr a i * b.repr x j) * b.repr (b i * b j) k := by
      rw [basis_repr_mul, Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · intro s hs hne
          have hsle := (weight_le_basisWeight b wt (Finsupp.mem_support_iff.mp hs)).trans_eq hjwt.symm
          have hw : wt (merge i s) ≤ wt k := by
            change wt (merge i s) ≤ wt (merge i j)
            rw [hwt, hwt]
            exact Nat.add_le_add_left hsle _
          have hz := (hprod i s).2 k hw (fun e => hne (hinj e).symm)
          rw [hz, mul_zero]
        · intro hd
          exact (hd (Finsupp.mem_support_iff.mpr hj)).elim
      · intro p hp hne
        apply Finset.sum_eq_zero
        intro s hs
        have hp' := ha.weight_lt_of_ne hne (Finsupp.mem_support_iff.mp hp)
        have hs' := (weight_le_basisWeight b wt (Finsupp.mem_support_iff.mp hs)).trans_eq hjwt.symm
        have hz : b.repr (b p * b s) k = 0 := by
          apply repr_eq_zero_of_basisWeight_lt
          change basisWeight b wt (b p * b s) < wt (merge i j)
          rw [(hprod p s).weight_eq, hwt, hwt]
          omega
        rw [hz, mul_zero]
      · intro hd
        exact (hd (Finsupp.mem_support_iff.mpr ha.1)).elim
    have hne := mul_ne_zero (mul_ne_zero ha.1 hj) (hprod i j).1
    rw [hx, map_zero, Finsupp.zero_apply] at hcoord
    exact hne hcoord.symm
  intro x y h
  apply sub_eq_zero.mp
  apply hker
  change a * x = a * y at h
  rw [mul_sub, h, sub_self]

end Multiplication

end QuantumCharacteristicIdentities.StandardPBW
