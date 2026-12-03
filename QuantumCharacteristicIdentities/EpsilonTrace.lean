module

public import QuantumCharacteristicIdentities.EpsilonContraction
public import QuantumCharacteristicIdentities.StandardTrace
public import QuantumCharacteristicIdentities.TopTrace
import Mathlib.Tactic.FieldSimp

/-!
# The standard quantum trace from the top antisymmetrizer

The first-coordinate contraction of the standard quantum Levi-Civita tensor
produces the diagonal quantum trace weight in both articles.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K : Type*} [Field K]

/-- Contraction of the standard top Levi-Civita tensor with its normalized dual.
The 1995 quantum trace is obtained by multiplying this first-leg matrix by `[n+1]_q`. -/
theorem standardTopWeight_eq (q : K) (hq : q ≠ 0) (n : ℕ)
    (hnorm : tensorEpsilonSquaredNorm q (n + 1) ≠ 0) :
    qInteger q (n + 1) • Trace.topWeight
      (fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilon q (Fin.cons p.1 p.2))
      (fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilonCovector q (n+1) (Fin.cons p.1 p.2)) =
      Matrix.diagonal (standardDEntry q) := by
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, Trace.topWeight, tensorEpsilonCovector, Pi.smul_apply]
  by_cases hab : a = b
  · subst b
    have hc (w : Fin n → Fin (n+1)) :
        tensorEpsilon q (Fin.cons a w) * ((tensorEpsilonSquaredNorm q (n+1))⁻¹ *
          tensorEpsilon q (Fin.cons a w)) =
        (tensorEpsilonSquaredNorm q (n+1))⁻¹ * tensorEpsilon q (Fin.cons a w) ^ 2 := by
      rw [pow_two, mul_left_comm]
    simp only [hc, ← Finset.mul_sum, Matrix.diagonal_apply_eq, tensorEpsilon_cons_sq_sum]
    apply mul_right_cancel₀ hnorm
    have hcancel : (qInteger q (n+1) * ((tensorEpsilonSquaredNorm q (n+1))⁻¹ *
        ((q ^ 2) ^ a.val * tensorEpsilonSquaredNorm q n))) * tensorEpsilonSquaredNorm q (n+1) =
        qInteger q (n+1) * ((q ^ 2) ^ a.val * tensorEpsilonSquaredNorm q n) := by
      rw [show (qInteger q (n+1) * ((tensorEpsilonSquaredNorm q (n+1))⁻¹ *
          ((q ^ 2) ^ a.val * tensorEpsilonSquaredNorm q n))) * tensorEpsilonSquaredNorm q (n+1) =
          (qInteger q (n+1) * ((q ^ 2) ^ a.val * tensorEpsilonSquaredNorm q n)) *
            ((tensorEpsilonSquaredNorm q (n+1))⁻¹ * tensorEpsilonSquaredNorm q (n+1)) by ac_rfl,
        inv_mul_cancel₀ hnorm, mul_one]
    have he : 2 * (a.val : ℤ) - ((n + 1 : ℕ) : ℤ) + 1 = ((2 * a.val : ℕ) : ℤ) - (n : ℤ) := by omega
    rw [hcancel, tensorEpsilonSquaredNorm_succ q hq n, standardDEntry, he, zpow_natCast_sub_natCast₀ hq, pow_mul, div_eq_mul_inv]
    have hq' : (q ^ n)⁻¹ * q ^ n = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq)
    rw [show ((q ^ 2) ^ a.val * (q ^ n)⁻¹) *
          (tensorEpsilonSquaredNorm q n * (qInteger q (n + 1) * q ^ n)) =
          (qInteger q (n+1) * ((q ^ 2) ^ a.val * tensorEpsilonSquaredNorm q n)) * ((q ^ n)⁻¹ * q ^ n) by ac_rfl,
      hq', mul_one]
  · have hc (w : Fin n → Fin (n+1)) :
        tensorEpsilon q (Fin.cons a w) * ((tensorEpsilonSquaredNorm q (n+1))⁻¹ *
          tensorEpsilon q (Fin.cons b w)) = 0 := by
      rw [mul_left_comm, tensorEpsilon_cons_mul_eq_zero_of_ne q hab, mul_zero]
    simp [hc, hab]

/-- Equation (2.23) for the first-leg contraction of the standard top antisymmetrizer. -/
theorem standardTopWeight_eq_closed (q : K) (hq : q ≠ 0) (n : ℕ)
    (hnorm : tensorEpsilonSquaredNorm q (n + 1) ≠ 0) :
    (qInteger q (n + 1) / q ^ (n + 1)) • Trace.topWeight
      (fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilon q (Fin.cons p.1 p.2))
      (fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilonCovector q (n+1) (Fin.cons p.1 p.2)) =
      Trace.weightOfInverse (standardRPartialTranspose (ι := Fin (n+1)) q)⁻¹ := by
  rw [standardTraceWeight_eq q hq, div_eq_mul_inv, mul_comm, mul_smul, standardTopWeight_eq q hq n hnorm]


/-- Compression of the first braiding by the standard epsilon projector on the
last `n + 1` legs. This is the specialization of (2.19) to `GL_q(n+1)`. -/
theorem standardTopWeight_compression (q : K) (hq : q ≠ 0) (n : ℕ)
    (hnorm : tensorEpsilonSquaredNorm q (n + 1) ≠ 0) :
    let u := fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilon q (Fin.cons p.1 p.2)
    let v := fun p : Fin (n+1) × (Fin n → Fin (n+1)) =>
      tensorEpsilonCovector q (n+1) (Fin.cons p.1 p.2)
    let P := Trace.insertTop u * Trace.removeTop v
    P * Trace.firstTwo (standardR q) * P = (q / newtonWeight q (n+1)) • P := by
  dsimp only
  let u := fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilon q (Fin.cons p.1 p.2)
  let v := fun p : Fin (n+1) × (Fin n → Fin (n+1)) =>
    tensorEpsilonCovector q (n+1) (Fin.cons p.1 p.2)
  let F := Trace.insertTop u
  let G := Trace.removeTop v
  let R := standardR (ι := Fin (n+1)) q
  let γ := qInteger q (n + 1) / q ^ (n + 1)
  change (F * G) * Trace.firstTwo R * (F * G) = (q / newtonWeight q (n+1)) • (F * G)
  have hQ : qInteger q (n + 1) ≠ 0 := by
    intro h
    exact hnorm (by rw [tensorEpsilonSquaredNorm_succ q hq, h, zero_mul, mul_zero])
  have hγ : γ ≠ 0 := div_ne_zero hQ (pow_ne_zero _ hq)
  have hweight : Trace.partial₂ (γ • Trace.topWeight u v) R = 1 := by
    rw [show γ • Trace.topWeight u v = _ from standardTopWeight_eq_closed q hq n hnorm]
    exact standardTraceWeight_markov q hq
  have hpart : Trace.partial₂ (Trace.topWeight u v) R = γ⁻¹ • (1 : Matrix (Fin (n+1)) (Fin (n+1)) K) := by
    rw [Trace.partial₂_scale_weight] at hweight
    calc
      _ = γ⁻¹ • (γ • Trace.partial₂ (Trace.topWeight u v) R) := by
        rw [smul_smul, inv_mul_cancel₀ hγ, one_smul]
      _ = _ := by rw [hweight]
  have hfirst : G * Trace.firstTwo R * F = γ⁻¹ • (1 : Matrix (Fin (n+1)) (Fin (n+1)) K) :=
    (Trace.removeTop_firstTwo_insertTop R u v).trans hpart
  have hscalar : γ⁻¹ = q / newtonWeight q (n+1) := by
    have hQ' : q ^ n * newtonWeight q (n+1) ≠ 0 := by
      simpa only [qInteger, Nat.add_sub_cancel] using hQ
    have hw := (mul_ne_zero_iff.mp hQ').2
    change (qInteger q (n + 1) / q ^ (n + 1))⁻¹ = q / newtonWeight q (n+1)
    simp only [inv_div, qInteger, Nat.add_sub_cancel, pow_succ q n]
    field_simp [hq, hw]
  calc
    _ = F * (G * Trace.firstTwo R * F) * G := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hfirst, hscalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

end QuantumCharacteristicIdentities
