module

public import QuantumCharacteristicIdentities.BraidWord
public import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Palindromic braid monodromy for the reflection equation -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open BraidWord
open scoped BigOperators

section Words

variable {M : Type*} [Monoid M]

/-- Send the first strand across the other strands and back, without inverses. -/
def braidMonodromy (r : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => 1
  | n + 1 => r a * braidMonodromy r (a + 1) n * r a

/-- The palindrome is a product of the ascending and descending braid words. -/
theorem braidMonodromy_eq (r : ℕ → M) (a n : ℕ) :
    braidMonodromy r a n = ascending r a n * descending r a n := by
  induction n generalizing a with
  | zero => simp [braidMonodromy, ascending, descending]
  | succ n ih => simp [braidMonodromy, ascending, descending, ih, mul_assoc]

/-- The neighboring braid relation transports the length-four reflection equation
across one more strand. -/
theorem reflection_transport {x y t : M}
    (hxy : x * y * x = y * x * y) (hxt : Commute x t)
    (hyt : y * t * y * t = t * y * t * y) :
    x * (y * t * y) * x * (y * t * y) = (y * t * y) * x * (y * t * y) * x := by
  calc
    _ = x * y * t * (y * x * y) * t * y := by simp only [mul_assoc]
    _ = x * y * t * (x * y * x) * t * y := by rw [hxy]
    _ = x * y * (t * x) * y * (x * t) * y := by simp only [mul_assoc]
    _ = x * y * (x * t) * y * (t * x) * y :=
      congrArg₂ (fun u v => x * y * u * y * v * y) hxt.eq.symm hxt.eq
    _ = (x * y * x) * t * y * t * x * y := by simp only [mul_assoc]
    _ = y * x * (y * t * y * t) * x * y := by rw [hxy]; simp only [mul_assoc]
    _ = y * x * (t * y * t * y) * x * y := by rw [hyt]
    _ = y * (x * t) * y * t * (y * x * y) := by simp only [mul_assoc]
    _ = y * (t * x) * y * t * (x * y * x) := by rw [hxt.eq, hxy]
    _ = y * t * x * y * (t * x) * y * x := by simp only [mul_assoc]
    _ = y * t * x * y * (x * t) * y * x := by rw [hxt.eq]
    _ = y * t * (x * y * x) * t * y * x := by simp only [mul_assoc]
    _ = _ := by rw [hxy]; simp only [mul_assoc]

/-- A braid generator commutes with a monodromy supported in distant positions. -/
theorem commute_braidMonodromy (r : ℕ → M) (a b n : ℕ)
    (far : ∀ j, b ≤ j → j < b + n → Commute (r a) (r j)) :
    Commute (r a) (braidMonodromy r b n) := by
  rw [braidMonodromy_eq]
  exact (commute_ascending r _ _ _ far).mul_right (commute_descending r _ _ _ far)

/-- The braid monodromy satisfies the reflection equation at the preceding generator. -/
theorem braidMonodromy_reflection (r : ℕ → M) (a n : ℕ)
    (braid : ∀ i, a ≤ i → i < a + n →
      r i * r (i + 1) * r i = r (i + 1) * r i * r (i + 1))
    (far : ∀ i j, a ≤ i → i + 1 < j → j ≤ a + n → Commute (r i) (r j)) :
    r a * braidMonodromy r (a + 1) n * r a * braidMonodromy r (a + 1) n =
      braidMonodromy r (a + 1) n * r a * braidMonodromy r (a + 1) n * r a := by
  induction n generalizing a with
  | zero => simp [braidMonodromy]
  | succ n ih =>
    change r a * (r (a + 1) * braidMonodromy r (a + 1 + 1) n * r (a + 1)) * r a *
        (r (a + 1) * braidMonodromy r (a + 1 + 1) n * r (a + 1)) = _
    exact reflection_transport (braid a le_rfl (by omega))
      (commute_braidMonodromy r a (a + 1 + 1) n
        (fun j hj hj' => far a j le_rfl (by omega) (by omega)))
      (ih (a + 1) (fun i hi hi' => braid i (by omega) (by omega))
        (fun i j hi hij hj => far i j (by omega) hij (by omega)))

end Words

section Correction

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- The recursion for the monodromy after subtracting the unit and dividing
formally by the Hecke parameter difference. -/
def braidMonodromyCorrection (r : ℕ → A) (a : ℕ) : ℕ → A
  | 0 => 0
  | n + 1 => r a + r a * braidMonodromyCorrection r (a + 1) n * r a

/-- Exact division of the monodromy difference by the Hecke parameter.
The formula holds without requiring the parameter to be regular. -/
theorem braidMonodromy_eq_one_add_correction (r : ℕ → A) (a n : ℕ) (δ : K)
    (hecke : ∀ i, a ≤ i → i < a + n → r i * r i = 1 + δ • r i) :
    braidMonodromy r a n = 1 + δ • braidMonodromyCorrection r a n := by
  induction n generalizing a with
  | zero => simp [braidMonodromy, braidMonodromyCorrection]
  | succ n ih =>
    rw [braidMonodromy, ih (a + 1) (fun i hi hi' => hecke i (by omega) (by omega))]
    rw [mul_add, mul_one, add_mul, hecke a le_rfl (by omega), braidMonodromyCorrection]
    simp only [mul_smul_comm, smul_mul_assoc, smul_add, add_assoc]

/-- The correction is the sum of the reflected single-strand braid terms. -/
theorem braidMonodromyCorrection_eq_sum (r : ℕ → A) (a n : ℕ) :
    braidMonodromyCorrection r a n =
      ∑ j ∈ Finset.range n, ascending r a j * r (a + j) * descending r a j := by
  induction n generalizing a with
  | zero => simp [braidMonodromyCorrection]
  | succ n ih =>
    rw [braidMonodromyCorrection, ih, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_mul]
    simp only [ascending, descending, Nat.add_zero, one_mul, mul_one, mul_assoc]
    rw [add_comm (r a)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show a + 1 + j = a + (j + 1) by omega]

variable {B : Type*} [Ring B]

/-- Coefficient specialization commutes with the monodromy correction. -/
theorem map_braidMonodromyCorrection (f : A →+* B) (r : ℕ → A) (a n : ℕ) :
    f (braidMonodromyCorrection r a n) =
      braidMonodromyCorrection (fun i => f (r i)) a n := by
  induction n generalizing a with
  | zero => simp [braidMonodromyCorrection]
  | succ n ih => simp [braidMonodromyCorrection, ih]

end Correction

end QuantumCharacteristicIdentities.StandardPBW
