module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Quantum Newton relations

The scalar normalizations and the alternating-sum argument in Pyatov–Saponov
(1995), equations (2.11)–(2.13), and Gurevich–Pyatov–Saponov (1997),
equations (3.3)–(3.5). The telescoping lemma takes the individual contraction
identities as hypotheses, in their original multiplication order.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

section Normalization

variable {K : Type*} [Field K]

/-- The coefficient `[n]_q / q^(n-1)`, extended at `q = 1` by its geometric sum. -/
def newtonWeight (q : K) (n : ℕ) : K :=
  ∑ j ∈ Finset.range n, ((q⁻¹) ^ 2) ^ j

/-- Symmetric quantum integer without a division by `q - q⁻¹`. -/
def qInteger (q : K) (n : ℕ) : K :=
  q ^ (n - 1) * newtonWeight q n

@[simp] theorem newtonWeight_zero (q : K) : newtonWeight q 0 = 0 := by
  simp [newtonWeight]

@[simp] theorem newtonWeight_one (q : K) : newtonWeight q 1 = 1 := by
  simp [newtonWeight]

@[simp] theorem newtonWeight_at_one (n : ℕ) : newtonWeight (1 : K) n = n := by
  simp [newtonWeight]

theorem newtonWeight_mul_one_sub (q : K) (n : ℕ) :
    newtonWeight q n * (1 - (q⁻¹) ^ 2) = 1 - ((q⁻¹) ^ 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [newtonWeight, Finset.sum_range_succ]
    change (newtonWeight q n + ((q⁻¹) ^ 2) ^ n) * (1 - (q⁻¹) ^ 2) = _
    rw [add_mul, ih, pow_succ]
    ring

theorem qInteger_eq_quotient (q : K) (hq : q ≠ 0) (hden : q - q⁻¹ ≠ 0) (n : ℕ) :
    qInteger q n = (q ^ n - (q⁻¹) ^ n) / (q - q⁻¹) := by
  rw [eq_div_iff hden]
  cases n with
  | zero => simp [qInteger]
  | succ n =>
    have hscalar : q - q⁻¹ = q * (1 - (q⁻¹) ^ 2) := by
      field_simp [hq]
    have hcancel : q ^ (n + 1) * (q⁻¹) ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
    rw [qInteger, Nat.add_sub_cancel, hscalar]
    calc
      q ^ n * newtonWeight q (n + 1) * (q * (1 - (q⁻¹) ^ 2)) =
          q ^ (n + 1) * (newtonWeight q (n + 1) * (1 - (q⁻¹) ^ 2)) := by
        rw [pow_succ]
        ring
      _ = q ^ (n + 1) * (1 - ((q⁻¹) ^ 2) ^ (n + 1)) := by
        rw [newtonWeight_mul_one_sub]
      _ = q ^ (n + 1) - (q⁻¹) ^ (n + 1) := by
        rw [← pow_mul, Nat.mul_comm 2 (n + 1), pow_mul, pow_two, mul_sub, mul_one,
          ← mul_assoc, hcancel, one_mul]

theorem newtonWeight_eq_qInteger_div (q : K) (hq : q ≠ 0) (n : ℕ) :
    newtonWeight q n = qInteger q n / q ^ (n - 1) := by
  rw [eq_div_iff (pow_ne_zero _ hq), qInteger, mul_comm]

/-- The reversed geometric-sum convention used by the antisymmetrizer recursion. -/
theorem qInteger_succ_mul_pow (q : K) (hq : q ≠ 0) (n : ℕ) :
    qInteger q (n + 1) * q ^ n = ∑ j ∈ Finset.range (n + 1), (q ^ 2) ^ j := by
  have hcancel : q ^ 2 * (q⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
  calc
    qInteger q (n + 1) * q ^ n = (q ^ 2) ^ n * newtonWeight q (n + 1) := by
      simp only [qInteger, Nat.add_sub_cancel, pow_two, mul_pow]
      ring
    _ = ∑ j ∈ Finset.range (n + 1), (q ^ 2) ^ (n - j) := by
      rw [newtonWeight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      calc
        (q ^ 2) ^ n * ((q⁻¹) ^ 2) ^ j =
            ((q ^ 2) ^ (n - j) * (q ^ 2) ^ j) * ((q⁻¹) ^ 2) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjn]
        _ = (q ^ 2) ^ (n - j) := by
          rw [mul_assoc, ← mul_pow, hcancel, one_pow, mul_one]
    _ = _ := Finset.sum_range_reflect (fun j => (q ^ 2) ^ j) (n + 1)

/-- The factorial of the normalized coefficients. -/
def weightFactorial (q : K) (n : ℕ) : K :=
  ∏ j ∈ Finset.range n, newtonWeight q (j + 1)

theorem weightFactorial_succ (q : K) (n : ℕ) :
    weightFactorial q (n + 1) = weightFactorial q n * newtonWeight q (n + 1) := by
  exact Finset.prod_range_succ _ _

theorem weightFactorial_ne_zero (q : K) {p n : ℕ}
    (hweight : ∀ j, 0 < j → j ≤ p → newtonWeight q j ≠ 0) (hn : n ≤ p) :
    weightFactorial q n ≠ 0 := by
  induction n with
  | zero => simp [weightFactorial]
  | succ n ih =>
    rw [weightFactorial_succ]
    exact mul_ne_zero (ih (by omega)) (hweight (n + 1) (by omega) hn)

/-- Normalization for the contracted minors against a top tensor and covector
whose pairing is one. This is the ratio in (3.4), fixed by its recurrence. -/
def minorNormalization (q : K) (p i : ℕ) : K :=
  weightFactorial q p / (weightFactorial q i * weightFactorial q (p - i))

theorem minorNormalization_step (q : K) {p j : ℕ} (hj : j < p)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0) :
    minorNormalization q p j * newtonWeight q (p - j) =
      minorNormalization q p (j + 1) * newtonWeight q (j + 1) := by
  have hsplit : p - j = (p - (j + 1)) + 1 := by omega
  have hj' : j + 1 ≤ p := by omega
  have hjp : j ≤ p := by omega
  have hrest : p - (j + 1) ≤ p := by omega
  have hnonrest : 0 < p - j := by omega
  have hrest' : p - j ≤ p := by omega
  have hfactor : weightFactorial q (p - j) =
      weightFactorial q (p - (j + 1)) * newtonWeight q (p - j) := by
    rw [hsplit, weightFactorial_succ]
  unfold minorNormalization
  rw [hfactor, weightFactorial_succ q j]
  field_simp [weightFactorial_ne_zero q hweight hjp,
    weightFactorial_ne_zero q hweight hrest,
    hweight (j + 1) (by omega) hj', hweight (p - j) hnonrest hrest']

theorem minorNormalization_one (q : K) {p : ℕ} (hp : 0 < p)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0) :
    minorNormalization q p 1 = newtonWeight q p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hm : m ≤ m + 1 := by omega
  unfold minorNormalization
  have hOne : weightFactorial q 1 = 1 := by
    simp [weightFactorial]
  rw [hOne, one_mul, Nat.succ_sub_one, weightFactorial_succ]
  exact mul_div_cancel_left₀ _ (weightFactorial_ne_zero q hweight hm)

/-- The symmetric quantum factorial. -/
def qFactorial (q : K) (n : ℕ) : K :=
  ∏ j ∈ Finset.range n, qInteger q (j + 1)

/-- The usual ratio of quantum factorials, with the upper index in the numerator. -/
def qBinomial (q : K) (p i : ℕ) : K :=
  qFactorial q p / (qFactorial q i * qFactorial q (p - i))

private def triangular : ℕ → ℕ
  | 0 => 0
  | n + 1 => triangular n + n

private theorem triangular_add (a b : ℕ) :
    triangular (a + b) = triangular a + triangular b + a * b := by
  induction b with
  | zero => simp [triangular]
  | succ b ih =>
    change triangular (a + b) + (a + b) = triangular a + (triangular b + b) + a * (b + 1)
    rw [ih, Nat.mul_succ]
    omega

private theorem qFactorial_eq (q : K) (n : ℕ) :
    qFactorial q n = q ^ triangular n * weightFactorial q n := by
  induction n with
  | zero => simp [triangular, qFactorial, weightFactorial]
  | succ n ih =>
    unfold qFactorial
    rw [Finset.prod_range_succ]
    change qFactorial q n * qInteger q (n + 1) = _
    rw [ih, qInteger, Nat.add_sub_cancel, weightFactorial_succ, triangular, pow_add]
    ring

/-- The normalization is `q^(-i(p-i))` times the symmetric Gaussian
coefficient, as required by the recurrence and the normalized first minor. -/
theorem minorNormalization_eq_binomial (q : K) (hq : q ≠ 0) {p i : ℕ} (hi : i ≤ p) :
    minorNormalization q p i = (q⁻¹) ^ (i * (p - i)) * qBinomial q p i := by
  have htri : triangular p = triangular i + triangular (p - i) + i * (p - i) := by
    calc
      triangular p = triangular (i + (p - i)) := by rw [Nat.add_sub_of_le hi]
      _ = _ := triangular_add i (p - i)
  have hd : q ^ triangular i * q ^ triangular (p - i) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hq)
  have he : (q⁻¹) ^ (i * (p - i)) * q ^ (i * (p - i)) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
  unfold minorNormalization qBinomial
  rw [qFactorial_eq q p, qFactorial_eq q i, qFactorial_eq q (p - i), htri, pow_add, pow_add]
  symm
  calc
    _ = ((q ^ triangular i * q ^ triangular (p - i)) * weightFactorial q p) /
        ((q ^ triangular i * q ^ triangular (p - i)) *
          (weightFactorial q i * weightFactorial q (p - i))) := by
      rw [← mul_div_assoc]
      congr 1
      · calc
          _ = ((q⁻¹) ^ (i * (p - i)) * q ^ (i * (p - i))) *
              ((q ^ triangular i * q ^ triangular (p - i)) * weightFactorial q p) := by ring
          _ = _ := by rw [he, one_mul]
      · ring
    _ = _ := mul_div_mul_left _ _ hd
end Normalization

section Newton

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- A signed form of the Newton relation at degree `i`. Here `σ 0 = 1`.
Multiplying by `(-1)^i` gives the sign convention with the minor term first. -/
def QuantumNewton (q : K) (s σ : ℕ → A) (i : ℕ) : Prop :=
  (∑ j ∈ Finset.range i, ((-1 : K) ^ j) • (s (i - j) * σ j)) +
    (((-1 : K) ^ i * newtonWeight q i) • σ i) = 0

/-- Equation (3.3) with the sign and order of its leading minor term. -/
theorem quantumNewton_iff_leading_minor (q : K) (s σ : ℕ → A) (i : ℕ) :
    QuantumNewton q s σ i ↔ newtonWeight q i • σ i +
      (∑ j ∈ Finset.range i, ((-1 : K) ^ (i - j)) • (s (i - j) * σ j)) = 0 := by
  have hsign (n : ℕ) : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hcoeff (j : ℕ) (hj : j ≤ i) : (-1 : K) ^ i * (-1 : K) ^ j = (-1 : K) ^ (i - j) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_add]
    rw [mul_assoc, hsign, mul_one]
  let a : K := (-1 : K) ^ i
  let x : A := (∑ j ∈ Finset.range i, ((-1 : K) ^ j) • (s (i - j) * σ j)) +
    ((a * newtonWeight q i) • σ i)
  have hx : a • x = newtonWeight q i • σ i +
      (∑ j ∈ Finset.range i, ((-1 : K) ^ (i - j)) • (s (i - j) * σ j)) := by
    dsimp only [x]
    rw [smul_add, Finset.smul_sum, smul_smul, ← mul_assoc, show a * a = 1 from hsign i,
      one_mul, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_smul, hcoeff j (Finset.mem_range.mp hj).le]
  change x = 0 ↔ _
  rw [← hx]
  exact ⟨fun h => by rw [h, smul_zero], fun h => by
    have hs := congrArg (fun y : A => a • y) h
    simpa only [smul_smul, show a * a = 1 from hsign i, one_smul, smul_zero] using hs⟩

/-- The common mixed contractions in the proof of (3.5).
`c 1` is the contraction of `L₁ ^ i` and `c i` the contraction defining `σ i`
before normalization. The interior equalities are precisely the two-term
expansion of `s(i-j) σ(j)`. -/
structure NewtonContractions (q : K) (p : ℕ) (s σ c : ℕ → A) (i : ℕ) : Prop where
  minor_zero : σ 0 = 1
  first : s i = minorNormalization q p 1 • c 1
  last : σ i = minorNormalization q p i • c i
  interior (j : ℕ) (hj : 0 < j) (hji : j < i) :
    s (i - j) * σ j =
      (minorNormalization q p j * newtonWeight q j) • c j +
      (minorNormalization q p j * newtonWeight q (p - j)) • c (j + 1)

private theorem alternatingSum_telescope (b : ℕ → A) (i : ℕ) :
    (∑ j ∈ Finset.range i, ((-1 : K) ^ j) • (b j + b (j + 1))) =
      b 0 - ((-1 : K) ^ i) • b i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, smul_add, pow_succ, mul_neg, mul_one, neg_smul]
    abel

/-- Alternating cancellation of (3.5) gives (3.3). This argument also proves
the telescoping step from (2.13) to (2.11) after normalizing the 1995 covector. -/
theorem NewtonContractions.newton {q : K} {p i : ℕ} {s σ c : ℕ → A}
    (h : NewtonContractions q p s σ c i) (hi : 0 < i) (hip : i ≤ p)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0) : QuantumNewton q s σ i := by
  let b (j : ℕ) : A :=
    if j = 0 then 0 else (minorNormalization q p j * newtonWeight q j) • c j
  have hterms (j : ℕ) (hj : j < i) : s (i - j) * σ j = b j + b (j + 1) := by
    cases j with
    | zero => simpa [h.minor_zero, b] using h.first
    | succ j =>
      have hj0 : 0 < j + 1 := by omega
      rw [h.interior _ hj0 hj, minorNormalization_step q (hj.trans_le hip) hweight]
      simp [b]
  unfold QuantumNewton
  rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : A => ((-1 : K) ^ j) • x)
    (hterms j (Finset.mem_range.mp hj))), alternatingSum_telescope]
  have hb : ((-1 : K) ^ i) • b i = (((-1 : K) ^ i * newtonWeight q i) • σ i) := by
    rw [h.last, smul_smul]
    simp [b, hi.ne', smul_smul, mul_left_comm, mul_comm]
  simp [hb, b]

/-- The positive-degree values of a sequence through degree `p`. -/
def degreeValues (f : ℕ → A) (p : ℕ) : Set A :=
  {x | ∃ n, 0 < n ∧ n ≤ p ∧ f n = x}

private theorem minors_mem_of_powers_mem {q : K} {p : ℕ} {s σ : ℕ → A}
    (hs : σ 0 = 1) (S : Subalgebra K A)
    (hwt : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    (hnewton : ∀ k, 0 < k → k ≤ p → QuantumNewton q s σ k)
    (hmem : ∀ k, 0 < k → k ≤ p → s k ∈ S) :
    ∀ i, i ≤ p → σ i ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hip
    by_cases hi : i = 0
    · rw [hi, hs]
      exact S.one_mem
    · let t := ∑ j ∈ Finset.range i, ((-1 : K) ^ j) • (s (i - j) * σ j)
      let a : K := (-1 : K) ^ i * newtonWeight q i
      have hrel : t + a • σ i = 0 := hnewton _ (by omega) hip
      have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (hwt _ (by omega) hip)
      have hterm : t ∈ S := by
        apply S.sum_mem
        intro j hj
        have hj' := Finset.mem_range.mp hj
        exact S.smul_mem (S.mul_mem (hmem _ (by omega) (by omega)) (ih _ hj' (by omega))) _
      have hσ : a • σ i = -t := by
        apply eq_neg_of_add_eq_zero_right
        exact hrel
      have hσ' : σ i = a⁻¹ • (-t) := by
        rw [← hσ, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [hσ']
      exact S.smul_mem (S.neg_mem hterm) _

private theorem powers_mem_of_minors_mem {q : K} {p : ℕ} {s σ : ℕ → A}
    (hs : σ 0 = 1) (S : Subalgebra K A)
    (hnewton : ∀ k, 0 < k → k ≤ p → QuantumNewton q s σ k)
    (hmem : ∀ k, 0 < k → k ≤ p → σ k ∈ S) :
    ∀ i, 0 < i → i ≤ p → s i ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi hip
    let f (j : ℕ) := ((-1 : K) ^ j) • (s (i - j) * σ j)
    let t := ∑ j ∈ (Finset.range i).erase 0, f j
    let a : K := (-1 : K) ^ i * newtonWeight q i
    have hrel : (∑ j ∈ Finset.range i, f j) + a • σ i = 0 := hnewton i hi hip
    rw [← Finset.sum_erase_add _ f (Finset.mem_range.mpr hi)] at hrel
    have hf : f 0 = s i := by simp [f, hs]
    rw [hf] at hrel
    have ht : t ∈ S := by
      apply S.sum_mem
      intro j hj
      have hje := Finset.mem_erase.mp hj
      have hj' := Finset.mem_range.mp hje.2
      have hj0 := hje.1
      exact S.smul_mem (S.mul_mem (ih _ (by omega) (by omega) (by omega))
        (hmem _ (by omega) (by omega))) _
    have heq : s i = -(t + a • σ i) := by
      apply eq_neg_of_add_eq_zero_left
      calc
        s i + (t + a • σ i) = (t + s i) + a • σ i := by abel
        _ = 0 := hrel
    rw [heq]
    exact S.neg_mem (S.add_mem ht (S.smul_mem (hmem i hi hip) a))

/-- The power sums and the minors generate the same subalgebra in degrees
through the Hecke rank, under the nonvanishing assumptions in Newton's recurrence. -/
theorem adjoin_degreeValues_eq_of_newton {q : K} {p : ℕ} {s σ : ℕ → A}
    (hs : σ 0 = 1)
    (hwt : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    (hnewton : ∀ k, 0 < k → k ≤ p → QuantumNewton q s σ k) :
    Algebra.adjoin K (degreeValues s p) = Algebra.adjoin K (degreeValues σ p) := by
  apply le_antisymm <;> apply Algebra.adjoin_le <;> intro x hx
  · obtain ⟨i, hi, hip, rfl⟩ := hx
    exact powers_mem_of_minors_mem hs _ hnewton
      (fun j hj hjp => Algebra.subset_adjoin (show σ j ∈ degreeValues σ p from ⟨j, hj, hjp, rfl⟩))
      i hi hip
  · obtain ⟨i, _, hip, rfl⟩ := hx
    exact minors_mem_of_powers_mem hs _ hwt hnewton
      (fun j hj hjp => Algebra.subset_adjoin (show s j ∈ degreeValues s p from ⟨j, hj, hjp, rfl⟩))
      i hip

/-- If the power sums are central, the contracted minors are also central. -/
theorem minors_mem_center_of_newton {q : K} {p : ℕ} {s σ : ℕ → A}
    (hs : σ 0 = 1)
    (hwt : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    (hnewton : ∀ k, 0 < k → k ≤ p → QuantumNewton q s σ k)
    (hcentral : ∀ k, 0 < k → k ≤ p → s k ∈ Subalgebra.center K A) :
    ∀ i, i ≤ p → σ i ∈ Subalgebra.center K A :=
  minors_mem_of_powers_mem hs _ hwt hnewton hcentral

/-- Any algebraic invariance of power sums transfers to the minors through
Newton's relations. For a coaction, take `g x = 1 ⊗ x`. -/
theorem minors_invariant_of_powers_invariant {B : Type*} [Ring B] [Algebra K B]
    {q : K} {p : ℕ} {s σ : ℕ → A} (hs : σ 0 = 1) (f g : A →ₐ[K] B)
    (hwt : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    (hnewton : ∀ k, 0 < k → k ≤ p → QuantumNewton q s σ k)
    (hfixed : ∀ k, 0 < k → k ≤ p → f (s k) = g (s k)) :
    ∀ i, i ≤ p → f (σ i) = g (σ i) :=
  minors_mem_of_powers_mem hs (AlgHom.equalizer f g) hwt hnewton hfixed

end Newton

end QuantumCharacteristicIdentities
