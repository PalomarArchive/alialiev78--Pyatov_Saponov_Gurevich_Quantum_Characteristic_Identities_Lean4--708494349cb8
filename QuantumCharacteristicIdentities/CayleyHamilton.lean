module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Group.Commute.Units

/-!
# Extracting the characteristic identity

The last step of the Cayley–Hamilton proofs in (2.14)–(2.17) of
Pyatov–Saponov and (3.6)–(3.8) of Gurevich–Pyatov–Saponov uses an
adjugate relation in an indeterminate. Evaluation with the matrix powers
on the left works over a noncommutative coefficient ring.
-/

@[expose] public section

open Polynomial
open scoped BigOperators Polynomial

namespace QuantumCharacteristicIdentities

variable {A : Type*} [Ring A]

/-- Evaluation of a polynomial with a central formal indeterminate at an
element `L`, placing powers of `L` to the left of the coefficients. -/
noncomputable def evalPowersOnLeft (L : A) : A[X] →+ A where
  toFun p := p.sum fun i a => L ^ i * a
  map_zero' := by simp
  map_add' p q := sum_add_index p q _ (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

@[simp] theorem evalPowersOnLeft_monomial (L a : A) (i : ℕ) :
    evalPowersOnLeft L (monomial i a) = L ^ i * a :=
  sum_monomial_index a _ (mul_zero _)

@[simp] theorem evalPowersOnLeft_C (L a : A) : evalPowersOnLeft L (C a) = a := by
  rw [← monomial_zero_left, evalPowersOnLeft_monomial, pow_zero, one_mul]

@[simp] theorem evalPowersOnLeft_X_mul (L : A) (p : A[X]) :
    evalPowersOnLeft L (X * p) = L * evalPowersOnLeft L p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial i a =>
      rw [X_mul_monomial, evalPowersOnLeft_monomial, evalPowersOnLeft_monomial, pow_succ', mul_assoc]

@[simp] theorem evalPowersOnLeft_mul_C (L a : A) (p : A[X]) :
    evalPowersOnLeft L (p * C a) = evalPowersOnLeft L p * a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial i b => rw [monomial_mul_C, evalPowersOnLeft_monomial, evalPowersOnLeft_monomial, mul_assoc]

@[simp] theorem evalPowersOnLeft_C_self_mul (L : A) (p : A[X]) :
    evalPowersOnLeft L (C L * p) = L * evalPowersOnLeft L p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial i a =>
      rw [C_mul_monomial, evalPowersOnLeft_monomial, evalPowersOnLeft_monomial, ← mul_assoc,
        (Commute.refl L).pow_left i |>.eq, mul_assoc]

/-- An adjugate identity implies the vanishing at `L`, even though the
coefficients of the adjugate can fail to commute with `L`. -/
theorem evalPowersOnLeft_eq_zero_of_adjugate (L : A) (B Δ : A[X])
    (h : (C L - X) * B = Δ) : evalPowersOnLeft L Δ = 0 := by
  rw [← h, sub_mul, map_sub, evalPowersOnLeft_C_self_mul, evalPowersOnLeft_X_mul, sub_self]

@[simp] theorem evalPowersOnLeft_neg_X_pow (L : A) (i : ℕ) :
    evalPowersOnLeft L ((-X) ^ i) = (-L) ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, ← C_1, evalPowersOnLeft_C]
  | succ i ih =>
      rw [pow_succ', neg_mul, map_neg, evalPowersOnLeft_X_mul, ih, pow_succ', neg_mul]

/-- The scalar characteristic polynomial with the sign convention of
equations (2.16) and (3.8). -/
noncomputable def signedCharacteristicPolynomial (p : ℕ) (σ : ℕ → A) : A[X] :=
  ∑ i ∈ Finset.range (p + 1), (-X) ^ i * C (σ (p - i))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coefficientwise scalar embedding followed by substitution yields the
matrix polynomial occurring in (2.17) and (3.6). -/
theorem evalPowersOnLeft_signedCharacteristicPolynomial (L : Matrix n n A) (p : ℕ) (σ : ℕ → A) :
    evalPowersOnLeft L ((signedCharacteristicPolynomial p σ).map (Matrix.scalar n)) =
      ∑ i ∈ Finset.range (p + 1), (-L) ^ i * Matrix.scalar n (σ (p - i)) := by
  unfold signedCharacteristicPolynomial
  change evalPowersOnLeft L ((Polynomial.mapRingHom (Matrix.scalar n))
      (∑ i ∈ Finset.range (p + 1), (-X) ^ i * C (σ (p - i)))) = _
  simp only [map_sum, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, map_X, map_C, evalPowersOnLeft_mul_C, evalPowersOnLeft_neg_X_pow]

/-- The last algebraic step from the adjugate identity to the cited
quantum Cayley–Hamilton formula. The adjugate identity is explicit as a
hypothesis. -/
theorem cayleyHamilton_of_adjugate (L : Matrix n n A) (p : ℕ) (σ : ℕ → A)
    (B : (Matrix n n A)[X])
    (h : (C L - X) * B = (signedCharacteristicPolynomial p σ).map (Matrix.scalar n)) :
    (∑ i ∈ Finset.range (p + 1), (-L) ^ i * Matrix.scalar n (σ (p - i))) = 0 := by
  rw [← evalPowersOnLeft_signedCharacteristicPolynomial]
  exact evalPowersOnLeft_eq_zero_of_adjugate L B _ h

/-- Separate the constant term from the characteristic identity. This
is the numerator identity for the inverse in the 1995 article. -/
theorem mul_inverseNumerator_of_cayleyHamilton (L : A) (p : ℕ) (σ : ℕ → A)
    (h : (∑ i ∈ Finset.range (p + 1), (-L) ^ i * σ (p - i)) = 0) :
    L * (∑ i ∈ Finset.range p, (-L) ^ i * σ (p - (i + 1))) = σ p := by
  have hsplit : σ p + (-L) * (∑ i ∈ Finset.range p, (-L) ^ i * σ (p - (i + 1))) = 0 := by
    rw [Finset.mul_sum]
    rw [Finset.sum_range_succ'] at h
    simpa only [pow_zero, one_mul, Nat.sub_zero, pow_succ', mul_assoc, add_comm] using h
  rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hsplit
  exact hsplit.symm

/-- In a ring where the constant coefficient is a unit, the formula
following (2.17) gives a two-sided inverse. The assumed commutations
hold when the characteristic coefficients are central. -/
theorem inverse_of_cayleyHamilton (L : A) (p : ℕ) (σ : ℕ → A) (d : Aˣ)
    (hd : (d : A) = σ p) (hc : ∀ i, Commute L (σ i))
    (h : (∑ i ∈ Finset.range (p + 1), (-L) ^ i * σ (p - i)) = 0) :
    let B := (↑(d⁻¹) : A) * (∑ i ∈ Finset.range p, (-L) ^ i * σ (p - (i + 1)))
    L * B = 1 ∧ B * L = 1 := by
  let N := ∑ i ∈ Finset.range p, (-L) ^ i * σ (p - (i + 1))
  have hn : L * N = σ p := mul_inverseNumerator_of_cayleyHamilton L p σ h
  have hdComm : Commute L (d : A) := hd ▸ hc p
  have hnComm : Commute L N :=
    Commute.sum_right _ _ _ fun i _ => ((Commute.refl L).neg_right.pow_right i).mul_right (hc _)
  have hb : Commute L ((↑(d⁻¹) : A) * N) := hdComm.units_inv_right.mul_right hnComm
  have hleft : L * ((↑(d⁻¹) : A) * N) = 1 := by
    rw [← mul_assoc, hdComm.units_inv_right.eq, mul_assoc, hn, ← hd, Units.inv_mul]
  exact ⟨hleft, hb.eq.symm.trans hleft⟩

/-- A weighted trace may be used in the consequence after (2.17) if it
is additive and respects multiplication by right scalar matrices. The
argument does not use cyclicity of the ordinary trace in the
noncommutative coefficient ring. -/
theorem trace_recurrence_of_cayleyHamilton (L : Matrix n n A) (p : ℕ) (σ : ℕ → A)
    (trace : Matrix n n A →+ A)
    (ht : ∀ M a, trace (M * Matrix.scalar n a) = trace M * a)
    (h : (∑ i ∈ Finset.range (p + 1), (-L) ^ i * Matrix.scalar n (σ (p - i))) = 0)
    (k : ℕ) :
    (∑ i ∈ Finset.range (p + 1), trace (L ^ (k + i)) * ((-1) ^ i * σ (p - i))) = 0 := by
  have h' := congrArg (fun M => trace (L ^ k * M)) h
  simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at h'
  rw [← h']
  apply Finset.sum_congr rfl
  intro i _
  have hsign : (-1 : Matrix n n A) ^ i = Matrix.scalar n ((-1 : A) ^ i) := by
    rw [map_pow, map_neg, map_one]
  symm
  calc
    trace (L ^ k * ((-L) ^ i * Matrix.scalar n (σ (p - i)))) =
        trace (L ^ (k + i) * Matrix.scalar n ((-1) ^ i * σ (p - i))) := by
      conv_lhs => rw [neg_pow', hsign, mul_assoc, ← map_mul, ← mul_assoc, ← pow_add]
    _ = _ := ht _ _

/-- The additive map `M ↦ tr(D M)` used to normalize quantum traces. -/
def matrixWeightedTrace (D : Matrix n n A) : Matrix n n A →+ A :=
  (Matrix.traceAddMonoidHom n A).comp
    { toFun := fun M => D * M
      map_zero' := mul_zero D
      map_add' := mul_add D }

theorem matrixWeightedTrace_mul_scalar (D M : Matrix n n A) (a : A) :
    matrixWeightedTrace D (M * Matrix.scalar n a) = matrixWeightedTrace D M * a := by
  change Matrix.trace (D * (M * Matrix.scalar n a)) = Matrix.trace (D * M) * a
  rw [← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Finset.sum_mul]

theorem matrixWeightedTrace_recurrence (D L : Matrix n n A) (p : ℕ) (σ : ℕ → A)
    (h : (∑ i ∈ Finset.range (p + 1), (-L) ^ i * Matrix.scalar n (σ (p - i))) = 0)
    (k : ℕ) :
    (∑ i ∈ Finset.range (p + 1), matrixWeightedTrace D (L ^ (k + i)) * ((-1) ^ i * σ (p - i))) = 0 :=
  trace_recurrence_of_cayleyHamilton L p σ (matrixWeightedTrace D)
    (matrixWeightedTrace_mul_scalar D) h k

/-!
## Tensor contraction of the adjugate identity

Combining the matrix entries into a polynomial of matrices only requires
finite index sets. The coefficient ring remains noncommutative.
-/

/-- The union of the coefficient supports of all matrix entries. -/
noncomputable def matrixPolynomialSupport (M : Matrix n n A[X]) : Finset ℕ :=
  (Finset.univ : Finset (n × n)).biUnion fun ij => (M ij.1 ij.2).support

/-- Read a finite matrix of polynomials as a polynomial of matrices. -/
noncomputable def polynomialFromEntries (M : Matrix n n A[X]) : (Matrix n n A)[X] :=
  ∑ k ∈ matrixPolynomialSupport M, monomial k (Matrix.of fun i j => (M i j).coeff k)

@[simp] theorem coeff_polynomialFromEntries (M : Matrix n n A[X]) (k : ℕ) (i j : n) :
    (polynomialFromEntries M).coeff k i j = (M i j).coeff k := by
  classical
  unfold polynomialFromEntries
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k ∈ matrixPolynomialSupport M
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · exact fun hn => (hn hk).elim
  · have hs : k ∉ (M i j).support := fun hm =>
      hk (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hm⟩)
    rw [notMem_support_iff] at hs
    rw [hs]
    have hzero : (∑ x ∈ matrixPolynomialSupport M,
        if x = k then Matrix.of (fun a b => (M a b).coeff x) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hne : a ≠ k := fun he => hk (he ▸ ha)
      simp [hne]
    simpa using congrArg (fun M : Matrix n n A => M i j) hzero

@[simp] theorem polynomialFromEntries_sub (B E : Matrix n n A[X]) :
    polynomialFromEntries (B - E) = polynomialFromEntries B - polynomialFromEntries E := by
  ext k i j
  simp only [coeff_polynomialFromEntries, coeff_sub, Matrix.sub_apply]

theorem polynomialFromEntries_C_mul (L : Matrix n n A) (B : Matrix n n A[X]) :
    polynomialFromEntries (L.map C * B) = C L * polynomialFromEntries B := by
  ext k i j
  rw [coeff_polynomialFromEntries, coeff_C_mul, Matrix.mul_apply, Matrix.mul_apply, finsetSum_coeff]
  simp only [Matrix.map_apply, coeff_C_mul, coeff_polynomialFromEntries]

theorem polynomialFromEntries_X_mul (B : Matrix n n A[X]) :
    polynomialFromEntries (Matrix.scalar n X * B) = X * polynomialFromEntries B := by
  ext k i j
  cases k with
  | zero => simp only [coeff_polynomialFromEntries, Matrix.scalar_apply, Matrix.diagonal_mul,
      coeff_X_mul_zero, Matrix.zero_apply]
  | succ k => simp only [coeff_polynomialFromEntries, Matrix.scalar_apply, Matrix.diagonal_mul, coeff_X_mul]

@[simp] theorem polynomialFromEntries_scalar (P : A[X]) :
    polynomialFromEntries (Matrix.scalar n P) = P.map (Matrix.scalar n) := by
  ext k i j
  by_cases hij : i = j <;> simp [coeff_map, hij]

/-- The matrix-of-polynomials form of the adjugate implication. -/
theorem cayleyHamilton_of_matrix_adjugate (L : Matrix n n A) (p : ℕ) (σ : ℕ → A)
    (B : Matrix n n A[X])
    (h : (L.map C - Matrix.scalar n X) * B = Matrix.scalar n (signedCharacteristicPolynomial p σ)) :
    (∑ i ∈ Finset.range (p + 1), (-L) ^ i * Matrix.scalar n (σ (p - i))) = 0 := by
  apply cayleyHamilton_of_adjugate L p σ (polynomialFromEntries B)
  have h' := congrArg polynomialFromEntries h
  rwa [sub_mul, polynomialFromEntries_sub, polynomialFromEntries_C_mul,
    polynomialFromEntries_X_mul, polynomialFromEntries_scalar, ← sub_mul] at h'

/-- Contract the tensor form of the adjugate equation using rectangular
matrices `u` and `v`, with the scalar contraction normalized to the unit.
The equation and the intertwining of `v` with the first-leg matrix are
explicit hypotheses. -/
theorem cayleyHamilton_of_tensor_contraction {m : Type*} [Fintype m] [DecidableEq m]
    (L : Matrix n n A) (p : ℕ) (σ : ℕ → A) (L₁ B : Matrix m m A[X])
    (u : Matrix m n A[X]) (v : Matrix n m A[X])
    (hvu : v * u = 1) (hL : v * L₁ = L.map C * v)
    (h : (L₁ - Matrix.scalar m X) * B * u = u * Matrix.scalar n (signedCharacteristicPolynomial p σ)) :
    (∑ i ∈ Finset.range (p + 1), (-L) ^ i * Matrix.scalar n (σ (p - i))) = 0 := by
  apply cayleyHamilton_of_matrix_adjugate L p σ (v * (B * u))
  have hX : v * Matrix.scalar m X = Matrix.scalar n X * v :=
    (Matrix.scalar_comm _ (fun a => commute_X a) v).symm
  calc
    (L.map C - Matrix.scalar n X) * (v * (B * u)) = v * ((L₁ - Matrix.scalar m X) * B * u) := by
      rw [← Matrix.mul_assoc (L.map C - Matrix.scalar n X), Matrix.sub_mul, ← hL,
        ← hX, ← Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, ← Matrix.mul_assoc, hvu, Matrix.one_mul]

end QuantumCharacteristicIdentities
