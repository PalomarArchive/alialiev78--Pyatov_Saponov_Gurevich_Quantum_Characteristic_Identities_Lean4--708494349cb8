module

public import QuantumCharacteristicIdentities.Antisymmetrizer
import Mathlib.Algebra.Ring.GeomSum

/-! # Nonvanishing of the scalar normalizers -/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K : Type*} [Field K]

/-- A geometric normalizer cannot vanish if its parameter to the given power differs from one. -/
theorem Hecke.geometric_ne_zero_of_pow_ne_one (z : K) {n : ℕ} (hn : z ^ n ≠ 1) :
    geometric z n ≠ 0 := by
  intro hz
  have h : geometric z n * (z - 1) = z ^ n - 1 := geom_sum_mul _ _
  rw [hz, zero_mul] at h
  exact hn (sub_eq_zero.mp h.symm)

/-- The finite-order condition for a single Newton weight. -/
theorem newtonWeight_ne_zero_of_pow_ne_one (q : K) (hq : q ≠ 0) {n : ℕ}
    (hn : q ^ (2 * n) ≠ 1) : newtonWeight q n ≠ 0 := by
  cases n with
  | zero => simp at hn
  | succ n =>
    intro hzero
    have h := qInteger_succ_mul_pow q hq n
    rw [qInteger, hzero, mul_zero, zero_mul] at h
    apply Hecke.geometric_ne_zero_of_pow_ne_one (q ^ 2) _ h.symm
    simpa only [← pow_mul] using hn

/-- If `q` is nonzero and is not a root of unity, every positive Newton weight is nonzero. -/
theorem newtonWeight_ne_zero_of_not_root_of_unity (q : K) (hq : q ≠ 0)
    (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) {n : ℕ} (hn : 0 < n) :
    newtonWeight q n ≠ 0 :=
  newtonWeight_ne_zero_of_pow_ne_one q hq (horder (2 * n) (by omega))

end QuantumCharacteristicIdentities
