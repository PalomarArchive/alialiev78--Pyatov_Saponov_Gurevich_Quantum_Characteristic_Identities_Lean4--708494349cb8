module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Symmetrization along a Hecke chain

The sum in (2.8) of the 1995 paper and (2.25) of the 1997 paper commutes
with the local Hecke operators. Its compression to an antisymmetric
projector reduces to a geometric sum.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Hecke

open scoped BigOperators

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- `Rᵢ ⋯ R₁ X R₁ ⋯ Rᵢ`, with the sequence `r` indexed from zero. -/
def transported (r : ℕ → A) (X : A) : ℕ → A
  | 0 => X
  | i + 1 => r i * transported r X i * r i

/-- Equation (2.8) of Pyatov–Saponov and (2.25) of Gurevich–Pyatov–Saponov. -/
def symmetrize (r : ℕ → A) (X : A) (n : ℕ) : A :=
  ∑ i ∈ Finset.range n, transported r X i

private theorem transported_far (r : ℕ → A) (X : A) (n j : ℕ) (hn : n < j)
    (hfar : ∀ a, a + 1 < j → Commute (r a) (r j))
    (hX : Commute X (r j)) : Commute (transported r X n) (r j) := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    have h := hfar n hn
    exact (h.mul_left (ih (by omega))).mul_left h

private theorem transported_adjacent (r : ℕ → A) (X : A) (j : ℕ)
    (hbraid : r j * r (j + 1) * r j = r (j + 1) * r j * r (j + 1))
    (hremote : Commute (transported r X j) (r (j + 1))) :
    Commute (transported r X (j + 2)) (r j) := by
  let T := transported r X j
  let x := r j
  let y := r (j + 1)
  change y * (x * T * x) * y * x = x * (y * (x * T * x) * y)
  calc
    y * (x * T * x) * y * x = y * x * T * (x * y * x) := by noncomm_ring
    _ = y * x * T * (y * x * y) := by rw [show x * y * x = y * x * y from hbraid]
    _ = y * x * (T * y) * x * y := by noncomm_ring
    _ = y * x * (y * T) * x * y := by rw [show T * y = y * T from hremote.eq]
    _ = (y * x * y) * T * x * y := by noncomm_ring
    _ = (x * y * x) * T * x * y := by rw [show x * y * x = y * x * y from hbraid]
    _ = x * (y * (x * T * x) * y) := by noncomm_ring

private theorem transported_below (r : ℕ → A) (X : A) (n j m : ℕ)
    (hn : j + 1 < n) (hm : n ≤ m)
    (hbraid : ∀ i, i + 2 ≤ m → r i * r (i + 1) * r i = r (i + 1) * r i * r (i + 1))
    (hfar : ∀ a b, b < m → a + 1 < b → Commute (r a) (r b))
    (hX : ∀ i < m, 0 < i → Commute X (r i)) : Commute (transported r X n) (r j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j + 1 = n
    · subst n
      exact transported_adjacent r X j (hbraid j (by omega))
        (transported_far r X j (j + 1) (by omega) (fun a => hfar a (j + 1) (by omega))
          (hX (j + 1) (by omega) (by omega)))
    · have hlt : j + 1 < n := by omega
      have far := (hfar j n (by omega) hlt).symm
      exact (far.mul_left (ih hlt (by omega))).mul_left far

private theorem neighbor_sum_commutes (r T : A) (δ : K)
    (h : r * r = 1 + δ • r) : Commute (T + r * T * r) r := by
  change (T + r * T * r) * r = r * (T + r * T * r)
  calc
    (T + r * T * r) * r = T * r + r * T * (r * r) := by noncomm_ring
    _ = T * r + r * T + δ • (r * T * r) := by
      rw [h, mul_add, mul_one, mul_smul_comm, ← add_assoc]
    _ = r * T + T * r + δ • (r * T * r) := by rw [add_comm (T * r)]
    _ = r * T + (r * r) * T * r := by
      rw [h, add_mul, one_mul, add_mul, smul_mul_assoc, smul_mul_assoc, ← add_assoc]
    _ = r * (T + r * T * r) := by noncomm_ring

/-- The operator (2.25) commutes with each adjacent Hecke operator. -/
theorem symmetrize_commutes (r : ℕ → A) (X : A) (δ : K) (n j : ℕ) (hj : j + 1 < n)
    (hquad : r j * r j = 1 + δ • r j)
    (hbraid : ∀ i, i + 2 < n → r i * r (i + 1) * r i = r (i + 1) * r i * r (i + 1))
    (hfar : ∀ a b, b + 1 < n → a + 1 < b → Commute (r a) (r b))
    (hX : ∀ i, i + 1 < n → 0 < i → Commute X (r i)) :
    Commute (symmetrize r X n) (r j) := by
  unfold symmetrize
  have hmem : j + 1 ∈ Finset.range n := Finset.mem_range.mpr hj
  have hkeep : j ∈ (Finset.range n).erase (j + 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hkeep, add_assoc]
  apply Commute.add_left ?_ (neighbor_sum_commutes (r j) (transported r X j) δ hquad)
  change (∑ i ∈ ((Finset.range n).erase (j + 1)).erase j, transported r X i) * r j = _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rcases Finset.mem_erase.mp hi with ⟨hne₁, hi⟩
  rcases Finset.mem_erase.mp hi with ⟨hne₂, hi⟩
  have hin := Finset.mem_range.mp hi
  by_cases h : i < j
  · exact (transported_far r X i j h (fun a => hfar a j hj) (hX j hj (by omega))).eq
  · exact (transported_below r X i j (n - 1) (by omega) (by omega)
      (fun i hi => hbraid i (by omega)) (fun a b hb => hfar a b (by omega))
      (fun i hi => hX i (by omega))).eq

/-- Compressing the symmetrizer to a common two-sided eigenspace multiplies
the compression of `X` by the geometric sum of the squared eigenvalue.
For the antisymmetric eigenspace this eigenvalue is `-q⁻¹`. -/
theorem symmetrize_compress (r : ℕ → A) (X P : A) (s : K) (n : ℕ)
    (hl : ∀ i, i + 1 < n → P * r i = s • P) (hr : ∀ i, i + 1 < n → r i * P = s • P) :
    P * symmetrize r X n * P = (∑ i ∈ Finset.range n, (s * s) ^ i) • (P * X * P) := by
  have compress (i : ℕ) (hi : i < n) :
      P * transported r X i * P = (s * s) ^ i • (P * X * P) := by
    induction i with
    | zero => simp [transported]
    | succ i ih =>
      have hn : i + 1 < n := by omega
      change P * (r i * transported r X i * r i) * P = _
      calc
        _ = (P * r i) * transported r X i * (r i * P) := by noncomm_ring
        _ = (s * s) • (P * transported r X i * P) := by
          rw [hl i hn, hr i hn, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
        _ = (s * s) ^ (i + 1) • (P * X * P) := by
          rw [ih (by omega), smul_smul, pow_succ, mul_comm (s * s)]
  simp only [symmetrize, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i ∈ Finset.range n, (s * s) ^ i • (P * X * P) :=
      Finset.sum_congr rfl fun i hi => compress i (Finset.mem_range.mp hi)
    _ = _ := by simp only [Algebra.smul_def, map_sum, Finset.sum_mul]

end QuantumCharacteristicIdentities.Hecke
