module

public import QuantumCharacteristicIdentities.Reflection
public import QuantumCharacteristicIdentities.StandardR
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Terminal principal-block specialization of the reflection algebra

The standard braid preserves the tensor square of a terminal interval.
The reflection equation for a matrix supported on that interval reduces
to the smaller reflection equation, because its two matrix factors
eliminate the mixed tensor sectors.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardCorner

open Matrix StandardBraid
open scoped BigOperators

variable {K A I J : Type*} [Field K] [Ring A] [Algebra K A]

/-- Extend a matrix by zero outside the indicated rows and columns. -/
noncomputable def pad (e : I ↪ J) (X : Matrix I I A) : Matrix J J A := by
  classical
  exact fun i j => if hi : i ∈ Set.range e then
    if hj : j ∈ Set.range e then X (Classical.choose hi) (Classical.choose hj) else 0
  else 0

@[simp] theorem pad_apply_image (e : I ↪ J) (X : Matrix I I A) (i j : I) :
    pad e X (e i) (e j) = X i j := by
  classical
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  have hj : e j ∈ Set.range e := ⟨j, rfl⟩
  simp only [pad, dite_eq_left hi, dite_eq_left hj]
  rw [e.injective (Classical.choose_spec hi), e.injective (Classical.choose_spec hj)]

theorem pad_apply_row (e : I ↪ J) (X : Matrix I I A) (i j : J) (hi : i ∉ Set.range e) :
    pad e X i j = 0 := by
  classical
  simp [pad, hi]

theorem pad_apply_col (e : I ↪ J) (X : Matrix I I A) (i j : J) (hj : j ∉ Set.range e) :
    pad e X i j = 0 := by
  classical
  by_cases hi : i ∈ Set.range e <;> simp [pad, hi, hj]

theorem sum_eq_sum_image_of_zero {B : Type*} [AddCommMonoid B] [Fintype I] [Fintype J]
    (e : I ↪ J) (f : J → B) (h : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply h
  simpa [Finset.mem_map] using hj

theorem pad_mul [Fintype I] [Fintype J] (e : I ↪ J) (X Y : Matrix I I A) :
    pad e (X * Y) = pad e X * pad e Y := by
  apply Matrix.ext
  intro i j
  by_cases hi : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨b, rfl⟩ := hj
      rw [pad_apply_image, Matrix.mul_apply, Matrix.mul_apply,
        sum_eq_sum_image_of_zero e _ (fun k hk => by rw [pad_apply_col _ _ _ _ hk, zero_mul])]
      simp only [pad_apply_image]
    · rw [pad_apply_col _ _ _ _ hj, Matrix.mul_apply]
      simp [pad_apply_col _ _ _ _ hj]
  · rw [pad_apply_row _ _ _ _ hi, Matrix.mul_apply]
    simp [pad_apply_row _ _ _ _ hi]

theorem pad_pow_succ [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ↪ J) (X : Matrix I I A) (k : ℕ) :
    pad e (X ^ (k + 1)) = (pad e X) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ (pad e X), pad_mul, ih]

section Braid

variable [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

local notation "Rₐ[" q "]" => Reflection.scalarMatrix (A := A) (standardR q)

omit [Fintype I] in
private theorem scalarBraid_apply (q : K) (i j : I × I) :
    (Rₐ[q] : Matrix (I × I) (I × I) A) i j =
      (if i = j.swap then algebraMap K A (swapWeight q j.1 j.2) else 0) +
      (if i = j then algebraMap K A (diagWeight q j.1 j.2) else 0) := by
  simp only [Reflection.scalarMatrix, Matrix.map_apply, standardR, StandardBraid.sparseMatrix,
    Matrix.of_apply, map_add]
  congr 1 <;> split <;> simp

theorem mul_scalarBraid_apply (q : K) (M : Matrix (I × I) (I × I) A) (i j : I × I) :
    (M * Rₐ[q] : Matrix (I × I) (I × I) A) i j =
      M i j.swap * algebraMap K A (swapWeight q j.1 j.2) +
        M i j * algebraMap K A (diagWeight q j.1 j.2) := by
  simp only [Matrix.mul_apply, scalarBraid_apply, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem scalarBraid_mul_apply (q : K) (M : Matrix (I × I) (I × I) A) (i j : I × I) :
    (Rₐ[q] * M : Matrix (I × I) (I × I) A) i j =
      algebraMap K A (swapWeight q i.1 i.2) * M i.swap j +
        algebraMap K A (diagWeight q i.1 i.2) * M i j := by
  have hs (k : I × I) : i = (k.2, k.1) ↔ k = i.swap := by
    rcases i with ⟨a,b⟩
    rcases k with ⟨x,y⟩
    simp [Prod.mk.injEq, eq_comm, and_comm]
  simp only [Matrix.mul_apply, scalarBraid_apply, Prod.swap, hs, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, swapWeight, eq_comm (a := i.2)]

/-- The two sparse terms of the braid yield a single swap contribution and
a diagonal sum in the middle of the reflection relation. -/
theorem firstLeg_sandwich_apply (q : K) (L : Matrix I I A) (a b c d : I) :
    (Reflection.firstLeg L * Rₐ[q] * Reflection.firstLeg L : Matrix (I × I) (I × I) A) (a,b) (c,d) =
      L a d * algebraMap K A (swapWeight q b d) * L b c +
      if b = d then ∑ x, L a x * algebraMap K A (diagWeight q x b) * L x c else 0 := by
  rw [Matrix.mul_apply]
  by_cases hbd : b = d
  · subst d
    simp [Fintype.sum_prod_type, mul_scalarBraid_apply, Reflection.firstLeg,
      ite_mul, mul_ite, add_mul, Finset.sum_add_distrib]
  · simp [Fintype.sum_prod_type, mul_scalarBraid_apply, Reflection.firstLeg,
      ite_mul, mul_ite, add_mul, hbd]

variable (e : I ↪o J)

omit [Fintype I] [Fintype J] in
private theorem pad_order_apply (X : Matrix I I A) (a b : I) :
    pad e.toEmbedding X (e a) (e b) = X a b :=
  pad_apply_image e.toEmbedding X a b

omit [Fintype I] [Fintype J] in
private theorem pad_prod_apply (X : Matrix (I × I) (I × I) A) (a b c d : I) :
    pad (e.toEmbedding.prodMap e.toEmbedding) X (e a, e b) (e c, e d) = X (a,b) (c,d) := by
  exact pad_apply_image (e.toEmbedding.prodMap e.toEmbedding) X (a,b) (c,d)

omit [Fintype I] [Fintype J] in
private theorem prod_mem_range_iff (a b : J) :
    (a,b) ∈ Set.range (e.toEmbedding.prodMap e.toEmbedding) ↔
      a ∈ Set.range e ∧ b ∈ Set.range e := by
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    exact ⟨⟨x, congrArg Prod.fst h⟩, ⟨y, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact ⟨(x,y),rfl⟩

theorem pad_sandwich (q : K) (L : Matrix I I A)
    (htail : ∀ x y, y ∉ Set.range e → y < e x) :
    Reflection.firstLeg (pad e.toEmbedding L) * Rₐ[q] * Reflection.firstLeg (pad e.toEmbedding L) =
      pad (e.toEmbedding.prodMap e.toEmbedding)
        (Reflection.firstLeg L * Rₐ[q] * Reflection.firstLeg L) := by
  apply Matrix.ext
  intro i j
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  rw [firstLeg_sandwich_apply]
  by_cases ha : a ∈ Set.range e
  · obtain ⟨a,rfl⟩ := ha
    by_cases hc : c ∈ Set.range e
    · obtain ⟨c,rfl⟩ := hc
      by_cases hb : b ∈ Set.range e
      · obtain ⟨b,rfl⟩ := hb
        by_cases hd : d ∈ Set.range e
        · obtain ⟨d,rfl⟩ := hd
          have hs :
              (∑ x, pad e.toEmbedding L (e a) x * algebraMap K A (diagWeight q x (e b)) *
                pad e.toEmbedding L x (e c)) =
                ∑ x, L a x * algebraMap K A (diagWeight q x b) * L x c := by
            rw [sum_eq_sum_image_of_zero e.toEmbedding _ (fun x hx => by
              rw [pad_apply_col _ _ _ _ hx, zero_mul, zero_mul])]
            apply Finset.sum_congr rfl
            intro x _
            change pad e.toEmbedding L (e a) (e x) * algebraMap K A (diagWeight q (e x) (e b)) *
              pad e.toEmbedding L (e x) (e c) = _
            rw [pad_order_apply, pad_order_apply]
            simp only [diagWeight, e.lt_iff_lt]
          rw [pad_prod_apply, firstLeg_sandwich_apply, hs]
          rw [pad_order_apply, pad_order_apply]
          simp only [swapWeight, e.injective.eq_iff]
        · have hbd : e b ≠ d := fun h => hd ⟨b,h⟩
          rw [pad_apply_col _ _ _ _ hd, zero_mul, zero_mul, ite_eq_right hbd, add_zero]
          exact (pad_apply_col _ _ _ _ (fun h => hd ((prod_mem_range_iff e _ _).mp h).2)).symm
      · have hs : (∑ x, pad e.toEmbedding L (e a) x * algebraMap K A (diagWeight q x b) *
            pad e.toEmbedding L x (e c)) = 0 := by
          apply Finset.sum_eq_zero
          intro x _
          by_cases hx : x ∈ Set.range e
          · obtain ⟨x,rfl⟩ := hx
            simp [diagWeight, not_lt_of_gt (htail x b hb)]
          · rw [pad_apply_col _ _ _ _ hx, zero_mul, zero_mul]
        rw [pad_apply_row _ _ _ _ hb, mul_zero, zero_add, hs, ite_self]
        exact (pad_apply_row _ _ _ _ (fun h => hb ((prod_mem_range_iff e _ _).mp h).2)).symm
    · rw [pad_apply_col _ _ _ _ hc, mul_zero, zero_add]
      simp only [pad_apply_col _ _ _ _ hc, mul_zero, Finset.sum_const_zero, ite_self]
      exact (pad_apply_col _ _ _ _ (fun h => hc ((prod_mem_range_iff e _ _).mp h).1)).symm
  · rw [pad_apply_row _ _ _ _ ha, zero_mul, zero_mul, zero_add]
    simp only [pad_apply_row _ _ _ _ ha, zero_mul, Finset.sum_const_zero, ite_self]
    exact (pad_apply_row _ _ _ _ (fun h => ha ((prod_mem_range_iff e _ _).mp h).1)).symm

theorem scalarBraid_mul_pad (q : K) (M : Matrix (I × I) (I × I) A) :
    Rₐ[q] * pad (e.toEmbedding.prodMap e.toEmbedding) M =
      pad (e.toEmbedding.prodMap e.toEmbedding) (Rₐ[q] * M) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i ∈ Set.range (e.toEmbedding.prodMap e.toEmbedding)
  · obtain ⟨⟨a,b⟩,rfl⟩ := hi
    by_cases hj : j ∈ Set.range (e.toEmbedding.prodMap e.toEmbedding)
    · obtain ⟨⟨c,d⟩,rfl⟩ := hj
      change (Rₐ[q] * pad (e.toEmbedding.prodMap e.toEmbedding) M :
        Matrix (J × J) (J × J) A) (e a,e b) (e c,e d) =
        pad (e.toEmbedding.prodMap e.toEmbedding) (Rₐ[q] * M) (e a,e b) (e c,e d)
      calc
        _ = _ := scalarBraid_mul_apply q (pad (e.toEmbedding.prodMap e.toEmbedding) M) _ _
        _ = (Rₐ[q] * M : Matrix (I × I) (I × I) A) (a,b) (c,d) := by
          rw [scalarBraid_mul_apply]
          change _ * pad (e.toEmbedding.prodMap e.toEmbedding) M (e b,e a) (e c,e d) +
            _ * pad (e.toEmbedding.prodMap e.toEmbedding) M (e a,e b) (e c,e d) = _
          rw [pad_prod_apply, pad_prod_apply]
          simp only [swapWeight, diagWeight, e.injective.eq_iff, e.lt_iff_lt, Prod.swap]
        _ = _ := (pad_prod_apply e _ _ _ _ _).symm
    · rw [scalarBraid_mul_apply, pad_apply_col _ _ _ _ hj, pad_apply_col _ _ _ _ hj,
        pad_apply_col _ _ _ _ hj, mul_zero, mul_zero, add_zero]
  · have hi' : i.swap ∉ Set.range (e.toEmbedding.prodMap e.toEmbedding) := by
      rcases i with ⟨a,b⟩
      simpa only [Prod.swap, prod_mem_range_iff, and_comm] using hi
    rw [scalarBraid_mul_apply, pad_apply_row _ _ _ _ hi', pad_apply_row _ _ _ _ hi,
      pad_apply_row _ _ _ _ hi, mul_zero, mul_zero, add_zero]

theorem pad_mul_scalarBraid (q : K) (M : Matrix (I × I) (I × I) A) :
    pad (e.toEmbedding.prodMap e.toEmbedding) M * Rₐ[q] =
      pad (e.toEmbedding.prodMap e.toEmbedding) (M * Rₐ[q]) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i ∈ Set.range (e.toEmbedding.prodMap e.toEmbedding)
  · obtain ⟨⟨a,b⟩,rfl⟩ := hi
    by_cases hj : j ∈ Set.range (e.toEmbedding.prodMap e.toEmbedding)
    · obtain ⟨⟨c,d⟩,rfl⟩ := hj
      change (pad (e.toEmbedding.prodMap e.toEmbedding) M * Rₐ[q] :
        Matrix (J × J) (J × J) A) (e a,e b) (e c,e d) =
        pad (e.toEmbedding.prodMap e.toEmbedding) (M * Rₐ[q]) (e a,e b) (e c,e d)
      calc
        _ = _ := mul_scalarBraid_apply q (pad (e.toEmbedding.prodMap e.toEmbedding) M) _ _
        _ = (M * Rₐ[q] : Matrix (I × I) (I × I) A) (a,b) (c,d) := by
          rw [mul_scalarBraid_apply]
          change pad (e.toEmbedding.prodMap e.toEmbedding) M (e a,e b) (e d,e c) * _ +
            pad (e.toEmbedding.prodMap e.toEmbedding) M (e a,e b) (e c,e d) * _ = _
          rw [pad_prod_apply, pad_prod_apply]
          simp only [swapWeight, diagWeight, e.injective.eq_iff, e.lt_iff_lt, Prod.swap]
        _ = _ := (pad_prod_apply e _ _ _ _ _).symm
    · have hj' : j.swap ∉ Set.range (e.toEmbedding.prodMap e.toEmbedding) := by
        rcases j with ⟨a,b⟩
        simpa only [Prod.swap, prod_mem_range_iff, and_comm] using hj
      rw [mul_scalarBraid_apply, pad_apply_col _ _ _ _ hj', pad_apply_col _ _ _ _ hj,
        pad_apply_col _ _ _ _ hj, zero_mul, zero_mul, add_zero]
  · rw [mul_scalarBraid_apply, pad_apply_row _ _ _ _ hi, pad_apply_row _ _ _ _ hi,
      pad_apply_row _ _ _ _ hi, zero_mul, zero_mul, add_zero]

theorem pad_satisfies (q : K) (L : Matrix I I A)
    (h : Reflection.Satisfies (standardR q) L) (htail : ∀ x y, y ∉ Set.range e → y < e x) :
    Reflection.Satisfies (standardR q) (pad e.toEmbedding L) := by
  let X := Reflection.firstLeg L
  let Y := Reflection.firstLeg (pad e.toEmbedding L)
  have h' : Rₐ[q] * (X * Rₐ[q] * X) = (X * Rₐ[q] * X) * Rₐ[q] := by
    simpa only [X, Reflection.Satisfies, Reflection.relationLeft, Reflection.relationRight,
      mul_assoc] using h
  change Rₐ[q] * Y * Rₐ[q] * Y = Y * Rₐ[q] * Y * Rₐ[q]
  calc
    _ = Rₐ[q] * (Y * Rₐ[q] * Y) := by simp only [mul_assoc]
    _ = pad (e.toEmbedding.prodMap e.toEmbedding) (Rₐ[q] * (X * Rₐ[q] * X)) :=
      (congrArg (Rₐ[q] * ·) (pad_sandwich e q L htail)).trans (scalarBraid_mul_pad e q _)
    _ = pad (e.toEmbedding.prodMap e.toEmbedding) ((X * Rₐ[q] * X) * Rₐ[q]) := congrArg _ h'
    _ = _ := (pad_mul_scalarBraid e q _).symm.trans
      (congrArg (· * Rₐ[q]) (pad_sandwich e q L htail).symm)

end Braid

end QuantumCharacteristicIdentities.StandardCorner
