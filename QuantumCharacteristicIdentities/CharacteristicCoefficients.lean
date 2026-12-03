module

public import QuantumCharacteristicIdentities.Newton
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar coefficients of the characteristic word

The elementary symmetric coefficient of the successive shifts is a
Gaussian binomial times a power of `q`. The power can be moved to the
other side by multiplying by the powers associated with the lengths of
the two braid blocks.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

private theorem newtonWeight_add (q : K) (m n : ℕ) :
    newtonWeight q (m + n) = newtonWeight q m + ((q⁻¹) ^ 2) ^ m * newtonWeight q n := by
  unfold newtonWeight
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_add]

private theorem minorNormalization_edge_zero (q : K) {p : ℕ}
    (hw : ∀ j, 0 < j → j ≤ p → newtonWeight q j ≠ 0) :
    minorNormalization q p 0 = 1 := by
  simpa [minorNormalization, weightFactorial, div_self] using
    (div_self (weightFactorial_ne_zero q hw (le_refl p)))

private theorem minorNormalization_edge_self (q : K) {p : ℕ}
    (hw : ∀ j, 0 < j → j ≤ p → newtonWeight q j ≠ 0) :
    minorNormalization q p p = 1 := by
  simpa [minorNormalization, weightFactorial, div_self] using
    (div_self (weightFactorial_ne_zero q hw (le_refl p)))

/-- The Gaussian-binomial recurrence in the paper's inverse-geometric normalization. -/
theorem minorNormalization_pascal (q : K) {p k : ℕ} (hk : k + 1 ≤ p)
    (hw : ∀ j, 0 < j → j ≤ p + 1 → newtonWeight q j ≠ 0) :
    minorNormalization q (p + 1) (k + 1) = minorNormalization q p (k + 1) +
      ((q⁻¹) ^ 2) ^ (p - k) * minorNormalization q p k := by
  have hsplit : p - k = (p - (k + 1)) + 1 := by omega
  have hF : weightFactorial q (p - k) =
      weightFactorial q (p - (k + 1)) * newtonWeight q (p - k) := by
    conv_lhs => rw [hsplit, weightFactorial_succ]
    rw [hsplit]
  have hW : newtonWeight q (p + 1) = newtonWeight q (p - k) +
      ((q⁻¹) ^ 2) ^ (p - k) * newtonWeight q (k + 1) := by
    conv_lhs => rw [show p + 1 = (p - k) + (k + 1) by omega, newtonWeight_add]
  unfold minorNormalization
  rw [show p + 1 - (k + 1) = p - k by omega, weightFactorial_succ q p, hW,
    weightFactorial_succ q k, hF]
  field_simp [weightFactorial_ne_zero q hw (show k ≤ p + 1 by omega),
    weightFactorial_ne_zero q hw (show p - (k + 1) ≤ p + 1 by omega),
    hw (k + 1) (by omega) (by omega), hw (p - k) (by omega) (by omega)]

private def shiftExponent (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, j

private theorem shiftExponent_succ (n : ℕ) : shiftExponent (n + 1) = shiftExponent n + n :=
  Finset.sum_range_succ _ _

/-- The coefficient of `X^k` in this polynomial is the elementary symmetric
polynomial of degree `p - k` in `1, q², …, q^(2(p-1))`. -/
noncomputable def geometricShiftPolynomial (q : K) (p : ℕ) : K[X] :=
  ∏ i ∈ Finset.range p, (X + C ((q ^ 2) ^ i))

private theorem geometricShiftPolynomial_succ (q : K) (p : ℕ) :
    geometricShiftPolynomial q (p + 1) =
      geometricShiftPolynomial q p * (X + C ((q ^ 2) ^ p)) :=
  Finset.prod_range_succ _ _

private theorem geometricShiftPolynomial_monic (q : K) (p : ℕ) :
    (geometricShiftPolynomial q p).Monic := by
  exact Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_add_C ((q ^ 2) ^ i)

private theorem geometricShiftPolynomial_natDegree (q : K) (p : ℕ) :
    (geometricShiftPolynomial q p).natDegree = p := by
  unfold geometricShiftPolynomial
  rw [Polynomial.natDegree_prod_of_monic (Finset.range p) (f := fun i => X + C ((q ^ 2) ^ i))
    (fun i _ => monic_X_add_C ((q ^ 2) ^ i))]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_id]

private theorem geometricShiftPolynomial_coeff_zero (q : K) (p : ℕ) :
    (geometricShiftPolynomial q p).coeff 0 = (q ^ 2) ^ shiftExponent p := by
  induction p with
  | zero => simp [geometricShiftPolynomial, shiftExponent]
  | succ p ih =>
    rw [geometricShiftPolynomial_succ, mul_add, coeff_add, coeff_mul_X_zero,
      coeff_mul_C, zero_add, ih, shiftExponent_succ, pow_add]

private theorem geometricShiftPolynomial_coeff_succ (q : K) (p k : ℕ) :
    (geometricShiftPolynomial q (p + 1)).coeff (k + 1) =
      (geometricShiftPolynomial q p).coeff k +
        (geometricShiftPolynomial q p).coeff (k + 1) * (q ^ 2) ^ p := by
  rw [geometricShiftPolynomial_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C]

private theorem mul_qinv_pow (q : K) (hq : q ≠ 0) {k p : ℕ} (hk : k ≤ p) :
    ((q⁻¹) ^ 2) ^ (p - k) * (q ^ 2) ^ p = (q ^ 2) ^ k := by
  conv_lhs => arg 2; rw [show p = (p - k) + k by omega, pow_add]
  rw [← mul_assoc, ← mul_pow, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_pow, one_mul]

private theorem geometricShiftPolynomial_coeff_scaled (q : K) (hq : q ≠ 0) {p k : ℕ}
    (hk : k ≤ p) (hw : ∀ j, 0 < j → j ≤ p → newtonWeight q j ≠ 0) :
    (geometricShiftPolynomial q p).coeff k * (q ^ 2) ^ shiftExponent k =
      (q ^ 2) ^ shiftExponent p * minorNormalization q p k := by
  induction p generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    simp [geometricShiftPolynomial, shiftExponent, minorNormalization_edge_zero q hw]
  | succ p ih =>
    let z := q ^ 2
    have hw' (j : ℕ) (hj : 0 < j) (hjp : j ≤ p) : newtonWeight q j ≠ 0 :=
      hw j hj (by omega)
    rcases k with _ | k
    · simp [geometricShiftPolynomial_coeff_zero, shiftExponent, minorNormalization_edge_zero q hw]
    · rcases eq_or_lt_of_le hk with heq | hlt
      · rw [heq, minorNormalization_edge_self q hw]
        have htop : (geometricShiftPolynomial q (p + 1)).coeff (p + 1) = 1 := by
          have h := geometricShiftPolynomial_monic q (p + 1)
          rw [Monic, ← coeff_natDegree, geometricShiftPolynomial_natDegree] at h
          exact h
        rw [htop, one_mul, mul_one]
      · have hkp : k + 1 ≤ p := by omega
        rw [geometricShiftPolynomial_coeff_succ, minorNormalization_pascal q hkp hw,
          add_mul, mul_add]
        change (_ * z ^ shiftExponent (k + 1) + _ * z ^ shiftExponent (k + 1)) = _
        calc
          _ = z ^ shiftExponent p * minorNormalization q p k * z ^ k +
              z ^ shiftExponent p * minorNormalization q p (k + 1) * z ^ p := by
            have hkterm : (geometricShiftPolynomial q p).coeff k * z ^ shiftExponent (k + 1) =
                z ^ shiftExponent p * minorNormalization q p k * z ^ k := by
              rw [shiftExponent_succ, pow_add, ← mul_assoc, ih (show k ≤ p by omega) hw']
            have hpterm : ((geometricShiftPolynomial q p).coeff (k + 1) * z ^ p) *
                z ^ shiftExponent (k + 1) =
                z ^ shiftExponent p * minorNormalization q p (k + 1) * z ^ p := by
              rw [mul_right_comm, ih hkp hw']
            rw [hkterm, hpterm]
          _ = _ := by
            rw [shiftExponent_succ, pow_add]
            have hscalar : ((q⁻¹) ^ 2) ^ (p - k) * z ^ p = z ^ k :=
              mul_qinv_pow q hq (show k ≤ p by omega)
            rw [← hscalar]
            ring

/-- Gaussian-binomial coefficient identity for the scalar expansion of the
characteristic polynomial, (2.16) in Pyatov–Saponov (1995). -/
theorem geometricShiftPolynomial_coeff_mul_power (q : K) (hq : q ≠ 0) {p k : ℕ}
    (hk : k ≤ p) (hw : ∀ j, 0 < j → j ≤ p → newtonWeight q j ≠ 0) :
    (geometricShiftPolynomial q p).coeff k * q ^ (k * (k - 1)) =
      q ^ (p * (p - 1)) * minorNormalization q p k := by
  have hpow (n : ℕ) : (q ^ 2) ^ shiftExponent n = q ^ (n * (n - 1)) := by
    rw [← pow_mul, Nat.mul_comm, shiftExponent, Finset.sum_range_id_mul_two]
  simpa only [hpow] using geometricShiftPolynomial_coeff_scaled q hq hk hw

/-- The coefficient written as a sum over the positions at which a shift is chosen. -/
theorem geometricShiftPolynomial_coeff_eq_subset_sum (q : K) {p k : ℕ} (hk : k ≤ p) :
    (geometricShiftPolynomial q p).coeff k =
      ∑ s ∈ (Finset.range p).powersetCard (p - k), (q ^ 2) ^ (∑ i ∈ s, i) := by
  unfold geometricShiftPolynomial
  rw [Finset.prod_X_add_C_coeff (Finset.range p) _ (by simpa only [Finset.card_range] using hk),
    Finset.card_range]
  exact Finset.sum_congr rfl fun s _ => Finset.prod_pow_eq_pow_sum s id (q ^ 2)

/-- Inserting the minus sign from each selected shift gives the corresponding
coefficient of the product of the actual characteristic shifts. -/
theorem geometricShiftPolynomial_signed_coeff (q : K) {p k : ℕ} (hk : k ≤ p) :
    (∏ i ∈ Finset.range p, (X - C ((q ^ 2) ^ i))).coeff k =
      (-1 : K) ^ (p - k) * (geometricShiftPolynomial q p).coeff k := by
  simp only [sub_eq_add_neg, ← map_neg C]
  rw [Finset.prod_X_add_C_coeff (Finset.range p) _ (by simpa only [Finset.card_range] using hk),
    Finset.card_range,
    geometricShiftPolynomial_coeff_eq_subset_sum q hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_neg, (Finset.mem_powersetCard.mp hs).2, Finset.prod_pow_eq_pow_sum]

end QuantumCharacteristicIdentities
