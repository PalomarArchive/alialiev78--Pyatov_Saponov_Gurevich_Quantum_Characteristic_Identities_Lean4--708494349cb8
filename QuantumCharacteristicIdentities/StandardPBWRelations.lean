module

public import QuantumCharacteristicIdentities.Reflection
public import QuantumCharacteristicIdentities.StandardR
public import Mathlib.Data.Prod.Lex
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Straightening relations for the standard reflection equation -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Matrix
open scoped BigOperators

variable {K I A : Type*} [CommRing K] [LinearOrder I] [Fintype I] [Ring A] [Algebra K A]

/-- The swap coefficient of the standard braid over a ring with a unit parameter. -/
def unitSwapWeight (q : Kˣ) (a b : I) : K := if a = b then (q : K) else 1

/-- The difference between the parameter and its inverse. -/
def unitDelta (q : Kˣ) : K := (q : K) - (↑q⁻¹ : K)

/-- The diagonal correction to the standard braid. -/
def unitDiagWeight (q : Kˣ) (a b : I) : K := if a < b then unitDelta q else 0

/-- The standard braid over a commutative ring with an invertible parameter. -/
def unitBraid (q : Kˣ) : Matrix (I × I) (I × I) K :=
  Matrix.of fun a b =>
    (if a = b.swap then unitSwapWeight q b.1 b.2 else 0) +
    (if a = b then unitDiagWeight q b.1 b.2 else 0)

omit [Fintype I] in
theorem unitBraid_eq_standardR {F : Type*} [Field F] (q : Fˣ) :
    unitBraid (I := I) q = standardR (q : F) := by
  ext a b
  simp [unitBraid, standardR_apply, unitSwapWeight, unitDiagWeight, unitDelta, Prod.swap]

local notation "Rₐ[" q "]" => Reflection.scalarMatrix (A := A) (unitBraid q)

omit [Fintype I] in
private theorem scalarBraid_apply (q : Kˣ) (i j : I × I) :
    (Rₐ[q] : Matrix (I × I) (I × I) A) i j =
      (if i = j.swap then algebraMap K A (unitSwapWeight q j.1 j.2) else 0) +
      (if i = j then algebraMap K A (unitDiagWeight q j.1 j.2) else 0) := by
  simp only [Reflection.scalarMatrix, Matrix.map_apply, unitBraid, Matrix.of_apply, map_add]
  congr 1 <;> split <;> simp

private theorem mul_scalarBraid_apply (q : Kˣ) (M : Matrix (I × I) (I × I) A) (i j : I × I) :
    (M * Rₐ[q] : Matrix (I × I) (I × I) A) i j =
      M i j.swap * algebraMap K A (unitSwapWeight q j.1 j.2) +
        M i j * algebraMap K A (unitDiagWeight q j.1 j.2) := by
  simp only [Matrix.mul_apply, scalarBraid_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem scalarBraid_mul_apply (q : Kˣ) (M : Matrix (I × I) (I × I) A) (i j : I × I) :
    (Rₐ[q] * M : Matrix (I × I) (I × I) A) i j =
      algebraMap K A (unitSwapWeight q i.1 i.2) * M i.swap j +
        algebraMap K A (unitDiagWeight q i.1 i.2) * M i j := by
  have hs (k : I × I) : i = (k.2, k.1) ↔ k = i.swap := by
    rcases i with ⟨a,b⟩
    rcases k with ⟨x,y⟩
    simp [Prod.swap, Prod.mk.injEq, eq_comm, and_comm]
  simp only [Matrix.mul_apply, scalarBraid_apply, hs, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, unitSwapWeight, Prod.swap, eq_comm (a := i.2)]

private theorem firstLeg_sandwich_apply (q : Kˣ) (L : Matrix I I A) (a b c d : I) :
    (Reflection.firstLeg L * Rₐ[q] * Reflection.firstLeg L : Matrix (I × I) (I × I) A) (a,b) (c,d) =
      L a d * algebraMap K A (unitSwapWeight q b d) * L b c +
      if b = d then ∑ x, L a x * algebraMap K A (unitDiagWeight q x b) * L x c else 0 := by
  rw [Matrix.mul_apply]
  by_cases hbd : b = d
  · subst d
    simp [Fintype.sum_prod_type, mul_scalarBraid_apply, Reflection.firstLeg,
      ite_mul, mul_ite, add_mul, Finset.sum_add_distrib]
  · simp [Fintype.sum_prod_type, mul_scalarBraid_apply, Reflection.firstLeg,
      ite_mul, mul_ite, add_mul, hbd]

private theorem left_sandwich (q : Kˣ) (L : Matrix I I A) :
    Reflection.relationLeft (unitBraid q) L =
      Rₐ[q] * (Reflection.firstLeg L * Rₐ[q] * Reflection.firstLeg L) := by
  simp only [Reflection.relationLeft, mul_assoc]

/-- The part of a matrix product whose contracted index is below `b`. -/
def lowerProduct (L : Matrix I I A) (a b c : I) : A :=
  ∑ x ∈ Finset.univ.filter (· < b), L a x * L x c

private theorem scalar_middle (r : K) (x y : A) :
    x * algebraMap K A r * y = r • (x * y) := by
  rw [← Algebra.commutes r x, Algebra.smul_def, mul_assoc]

private theorem sandwich_apply (q : Kˣ) (L : Matrix I I A) (a b c d : I) :
    (Reflection.firstLeg L * Rₐ[q] * Reflection.firstLeg L : Matrix (I × I) (I × I) A) (a,b) (c,d) =
      unitSwapWeight q b d • (L a d * L b c) +
        if b = d then unitDelta q • lowerProduct L a b c else 0 := by
  rw [firstLeg_sandwich_apply, scalar_middle]
  split
  · rw [lowerProduct, Finset.smul_sum, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [scalar_middle]
    by_cases hx : x < b <;> simp [unitDiagWeight, hx]
  · rfl

/-- The full entrywise quadratic relation, with one sum for each contracted index. -/
theorem unit_entry_relation (q : Kˣ) (L : Matrix I I A) (hL : Reflection.Satisfies (unitBraid q) L)
    (a b c d : I) :
    unitSwapWeight q a b • (unitSwapWeight q a d • (L b d * L a c) +
        if a = d then unitDelta q • lowerProduct L b a c else 0) +
      unitDiagWeight q a b • (unitSwapWeight q b d • (L a d * L b c) +
        if b = d then unitDelta q • lowerProduct L a b c else 0) =
    unitSwapWeight q c d • (unitSwapWeight q b c • (L a c * L b d) +
        if b = c then unitDelta q • lowerProduct L a b d else 0) +
      unitDiagWeight q c d • (unitSwapWeight q b d • (L a d * L b c) +
        if b = d then unitDelta q • lowerProduct L a b c else 0) := by
  have h := congrArg (fun M : Matrix (I × I) (I × I) A => M (a,b) (c,d)) hL
  rw [left_sandwich, Reflection.relationRight, scalarBraid_mul_apply, mul_scalarBraid_apply] at h
  simp only [Prod.swap_prod_mk, sandwich_apply, ← Algebra.smul_def] at h
  rw [← Algebra.commutes (unitSwapWeight q c d) _,
    ← Algebra.commutes (unitDiagWeight q c d) _, ← Algebra.smul_def, ← Algebra.smul_def] at h
  exact h

/-- The span of products whose first matrix entry is lexicographically before `w`. -/
def earlierProducts (L : Matrix I I A) (w : I × I) : Submodule K A :=
  Submodule.span K {z | ∃ u v : I × I, toLex u < toLex w ∧ z = L u.1 u.2 * L v.1 v.2}

omit [Fintype I] in
private theorem earlierProducts_mul (L : Matrix I I A) {a b c d : I} {w : I × I}
    (h : toLex (a,b) < toLex w) :
    L a b * L c d ∈ earlierProducts (K := K) L w :=
  Submodule.subset_span ⟨(a,b), (c,d), h, rfl⟩

private theorem earlierProducts_lower (L : Matrix I I A) {a b c : I} {w : I × I}
    (h : ∀ x < b, toLex (a,x) < toLex w) :
    lowerProduct L a b c ∈ earlierProducts (K := K) L w := by
  apply Submodule.sum_mem
  intro x hx
  exact earlierProducts_mul L (h x (Finset.mem_filter.mp hx).2)

omit [Fintype I] in
private theorem earlierProducts_smul_iff {L : Matrix I I A} {w : I × I} {r : K} {x : A}
    (hr : IsUnit r) :
    r • x ∈ earlierProducts (K := K) L w ↔ x ∈ earlierProducts (K := K) L w := by
  obtain ⟨u, rfl⟩ := hr
  exact ⟨fun h => by
    simpa [smul_smul] using (earlierProducts (K := K) L w).smul_mem (↑u⁻¹ : K) h,
    (earlierProducts (K := K) L w).smul_mem _⟩

omit [Fintype I] in
private theorem unitSwapWeight_isUnit (q : Kˣ) (a b : I) :
    IsUnit (unitSwapWeight q a b) := by
  unfold unitSwapWeight
  split
  · exact q.isUnit
  · exact isUnit_one

/-- An out-of-order quadratic product is in the span of lexicographically smaller products. -/
theorem unit_product_mem_earlierProducts (q : Kˣ)
    (L : Matrix I I A) (hL : Reflection.Satisfies (unitBraid q) L)
    {a b c d : I} (hlt : toLex (a,c) < toLex (b,d)) :
    L b d * L a c ∈ earlierProducts (K := K) L (b,d) := by
  let S := earlierProducts (K := K) L (b,d)
  have hleftLower : (if a = d then unitDelta q • lowerProduct L b a c else 0) ∈ S := by
    split
    · rename_i h
      exact S.smul_mem _ (earlierProducts_lower L
        (fun x hx => Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h ▸ hx⟩)))
    · exact S.zero_mem
  have hrightMain : L a c * L b d ∈ S := earlierProducts_mul L hlt
  have hrightLower : (if b = c then unitDelta q • lowerProduct L a b d else 0) ∈ S := by
    split
    · rename_i h
      subst c
      exact S.smul_mem _ (earlierProducts_lower L (fun x hx =>
        (show toLex (a,x) < toLex (a,b) from Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, hx⟩)).trans hlt))
    · exact S.zero_mem
  have hcommonLower : (if b = d then unitDelta q • lowerProduct L a b c else 0) ∈ S := by
    split
    · rename_i he
      exact S.smul_mem _ (earlierProducts_lower L (fun x hx => by
        apply Prod.Lex.toLex_lt_toLex.mpr
        rcases Prod.Lex.toLex_lt_toLex.mp hlt with hab | ⟨hab, _⟩
        · exact .inl hab
        · exact .inr ⟨hab, he ▸ hx⟩))
    · exact S.zero_mem
  have hEq := unit_entry_relation q L hL a b c d
  rcases Prod.Lex.toLex_lt_toLex.mp hlt with hab | ⟨hab, hcd⟩
  · have hcommonMain : L a d * L b c ∈ S :=
      earlierProducts_mul L (Prod.Lex.toLex_lt_toLex.mpr (.inl hab))
    have hother := S.add_mem (S.smul_mem (unitSwapWeight q c d)
      (S.add_mem (S.smul_mem (unitSwapWeight q b c) hrightMain) hrightLower))
      (S.smul_mem (unitDiagWeight q c d)
        (S.add_mem (S.smul_mem (unitSwapWeight q b d) hcommonMain) hcommonLower))
    rw [← hEq] at hother
    have hz := S.sub_mem hother (S.smul_mem (unitDiagWeight q a b)
      (S.add_mem (S.smul_mem (unitSwapWeight q b d) hcommonMain) hcommonLower))
    rw [add_sub_cancel_right] at hz
    have hv := (earlierProducts_smul_iff (unitSwapWeight_isUnit q a b)).mp hz
    have hu := S.sub_mem hv hleftLower
    rw [add_sub_cancel_right] at hu
    exact (earlierProducts_smul_iff (unitSwapWeight_isUnit q a d)).mp hu
  · change a = b at hab
    change c < d at hcd
    subst b
    let x := unitSwapWeight q a d • (L a d * L a c) +
      if a = d then unitDelta q • lowerProduct L a a c else 0
    let y := unitSwapWeight q c d • (unitSwapWeight q a c • (L a c * L a d) +
      if a = c then unitDelta q • lowerProduct L a a d else 0)
    have he : (q : K) • x = y + unitDelta q • x := by
      simpa only [x, y, unitDiagWeight, lt_irrefl, hcd, ite_false, ite_true, zero_smul,
        add_zero, show unitSwapWeight q a a = (q : K) from ite_eq_left rfl] using hEq
    have hw : (↑q⁻¹ : K) • x = y := by
      calc
        _ = ((q : K) - unitDelta q) • x := by rw [unitDelta, sub_sub_cancel]
        _ = _ := by rw [sub_smul, he, add_sub_cancel_right]
    have hy : y ∈ S :=
      S.smul_mem _ (S.add_mem (S.smul_mem _ hrightMain) hrightLower)
    rw [← hw] at hy
    have hx := (earlierProducts_smul_iff (q⁻¹).isUnit).mp hy
    have hz := S.sub_mem hx hleftLower
    change (unitSwapWeight q a d • (L a d * L a c) +
      (if a = d then unitDelta q • lowerProduct L a a c else 0)) -
      (if a = d then unitDelta q • lowerProduct L a a c else 0) ∈ S at hz
    rw [add_sub_cancel_right] at hz
    exact (earlierProducts_smul_iff (unitSwapWeight_isUnit q a d)).mp hz

section Field

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

/-- Out-of-order products in the field-valued standard reflection equation straighten. -/
theorem product_mem_earlierProducts {q : F} (hq : q ≠ 0)
    (L : Matrix I I B) (hL : Reflection.Satisfies (standardR q) L)
    {a b c d : I} (hlt : toLex (a,c) < toLex (b,d)) :
    L b d * L a c ∈ earlierProducts (K := F) L (b,d) :=
  unit_product_mem_earlierProducts (Units.mk0 q hq) L
    (by rwa [unitBraid_eq_standardR]) hlt

end Field

end QuantumCharacteristicIdentities.StandardPBW
