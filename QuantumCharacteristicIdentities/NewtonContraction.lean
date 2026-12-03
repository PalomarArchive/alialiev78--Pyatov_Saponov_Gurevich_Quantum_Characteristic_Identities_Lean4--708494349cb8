module

public import QuantumCharacteristicIdentities.BraidWord
public import QuantumCharacteristicIdentities.Newton

/-! # The mixed-contraction expansion for quantum Newton identities

The tensor operator algebra is represented here by an associative algebra. The
top antisymmetrizer induces a normalized linear contraction with prescribed
left and right eigenvalues. The trace-compression equality is the input from
the tensor construction. Splitting the braid sum at `j`, moving the two caps,
and rearranging its second word give the two terms of equation (3.5).
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open BraidWord
open scoped BigOperators

section Contractions

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- The sum of braid sandwiches of `X` over the first `p` slots. -/
def braidSymmetrizer (r : ℕ → B) (p : ℕ) (X : B) : B :=
  ∑ k ∈ Finset.range p, descending r 1 k * X * ascending r 1 k

/-- Conditions on a contraction against the covector and vector of a
normalized rank-one top antisymmetrizer. -/
structure TopContraction (q : K) (r : ℕ → B) (p : ℕ) (eval : B →ₗ[K] A) : Prop where
  unit : eval 1 = 1
  left (k : ℕ) (hk : 0 < k) (hkp : k < p) (X : B) :
    eval (r k * X) = (-q⁻¹ : K) • eval X
  right (k : ℕ) (hk : 0 < k) (hkp : k < p) (X : B) :
    eval (X * r k) = (-q⁻¹ : K) • eval X

variable {q : K} {r : ℕ → B} {p : ℕ} {eval : B →ₗ[K] A}

theorem TopContraction.left_descending (h : TopContraction q r p eval)
    {a n : ℕ} (ha : 0 < a) (hn : a + n ≤ p) (X : B) :
    eval (descending r a n * X) = ((-q⁻¹ : K) ^ n) • eval X := by
  induction n generalizing a X with
  | zero => simp [descending]
  | succ n ih =>
    rw [descending, mul_assoc, ih (by omega) (by omega), h.left a ha (by omega),
      smul_smul, pow_succ]

theorem TopContraction.right_ascending (h : TopContraction q r p eval)
    {a n : ℕ} (ha : 0 < a) (hn : a + n ≤ p) (X : B) :
    eval (X * ascending r a n) = ((-q⁻¹ : K) ^ n) • eval X := by
  induction n generalizing a X with
  | zero => simp [ascending]
  | succ n ih =>
    rw [ascending, ← mul_assoc, ih (by omega) (by omega), h.right a ha (by omega),
      smul_smul, pow_succ]

theorem TopContraction.right_descending (h : TopContraction q r p eval)
    {a n : ℕ} (ha : 0 < a) (hn : a + n ≤ p) (X : B) :
    eval (X * descending r a n) = ((-q⁻¹ : K) ^ n) • eval X := by
  induction n generalizing a X with
  | zero => simp [descending]
  | succ n ih =>
    rw [descending, ← mul_assoc, h.right a ha (by omega), ih (by omega) (by omega),
      smul_smul, pow_succ']

private theorem paired_caps (q : K) (k : ℕ) (x : A) :
    ((-q⁻¹ : K) ^ k) • (((-q⁻¹ : K) ^ k) • x) = (((q⁻¹) ^ 2) ^ k) • x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, ← pow_two]

private theorem newtonWeight_smul (q : K) (p : ℕ) (x : A) :
    newtonWeight q p • x = ∑ k ∈ Finset.range p, (((q⁻¹) ^ 2) ^ k) • x := by
  simp only [newtonWeight, Algebra.smul_def, map_sum, Finset.sum_mul]

theorem TopContraction.symmetrizer_eval (h : TopContraction q r p eval) (X : B) :
    eval (braidSymmetrizer r p X) = newtonWeight q p • eval X := by
  rw [braidSymmetrizer, map_sum, newtonWeight_smul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkp := Finset.mem_range.mp hk
  rw [mul_assoc, h.left_descending (by omega) (by omega),
    h.right_ascending (by omega) (by omega), paired_caps]

variable
  (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
  (far : ∀ k l, k + 1 < l → Commute (r k) (r l))
  (reflection : r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)

include braid far reflection

/-- The two-term expansion of the contraction in equation (3.5), before
multiplication by the normalization `αⱼ`. -/
theorem TopContraction.symmetrizer_mul_power (h : TopContraction q r p eval)
    {j : ℕ} (hj : j < p) (X : B) :
    eval (braidSymmetrizer r p X * ascending r 0 j ^ j) =
      newtonWeight q j • eval (X * ascending r 0 j ^ j) +
      newtonWeight q (p - j) • eval (X * ascending r 1 j * ascending r 0 (j + 1) ^ j) := by
  let Z := ascending r 0 j ^ j
  let C (k : ℕ) := eval (descending r 1 k * X * ascending r 1 k * Z)
  have hlow (k : ℕ) (hk : k < j) : C k = (((q⁻¹) ^ 2) ^ k) • eval (X * Z) := by
    have hcomm : Commute (ascending r 1 k) Z := by
      symm
      apply commute_ascending
      intro l hl hl'
      exact (commute_newton_power r braid far reflection j l (by omega) (by omega)).symm
    have heq : descending r 1 k * X * ascending r 1 k * Z =
        descending r 1 k * ((X * Z) * ascending r 1 k) := by
      calc
        _ = descending r 1 k * X * (ascending r 1 k * Z) := by rw [mul_assoc]
        _ = _ := by rw [hcomm.eq]; simp only [mul_assoc]
    unfold C
    rw [heq, h.left_descending (by omega) (by omega),
      h.right_ascending (by omega) (by omega), paired_caps]
  have hhigh (k : ℕ) (hk : k < p - j) :
      C (j + k) = (((q⁻¹) ^ 2) ^ k) • C j := by
    have hcomm : Commute (ascending r (1 + j) k) Z := by
      apply Commute.pow_right
      apply commute_ascending
      intro l _ hl'
      symm
      apply commute_ascending
      intro t ht _
      exact far l t (by omega)
    have heq : descending r 1 (j + k) * X * ascending r 1 (j + k) * Z =
        descending r (1 + j) k *
          ((descending r 1 j * X * ascending r 1 j * Z) * ascending r (1 + j) k) := by
      rw [descending_split r 1 j k, ascending_split r 1 j k]
      simp only [mul_assoc, hcomm.eq]
    unfold C
    rw [heq, h.left_descending (by omega) (by omega),
      h.right_ascending (by omega) (by omega), paired_caps]
  have hmid : C j = eval (X * ascending r 1 j * ascending r 0 (j + 1) ^ j) := by
    unfold C
    rw [show descending r 1 j * X * ascending r 1 j * Z =
        descending r 1 j * (X * ascending r 1 j * Z) by simp only [mul_assoc],
      h.left_descending (by omega) (by omega), ← h.right_descending (a := 1) (n := j) (by omega) (by omega),
      mul_assoc (X * ascending r 1 j), newton_word_identity r braid far j]
  have hsplit : j + (p - j) = p := by omega
  rw [braidSymmetrizer, Finset.sum_mul, map_sum]
  change (∑ k ∈ Finset.range p, C k) = _
  rw [← hsplit, Finset.sum_range_add]
  simp only [Nat.add_sub_cancel_left]
  rw [newtonWeight_smul, newtonWeight_smul]
  congr 1
  · exact Finset.sum_congr rfl (fun k hk => hlow k (Finset.mem_range.mp hk))
  · exact Finset.sum_congr rfl (by
      intro k hk
      rw [hhigh k (Finset.mem_range.mp hk), hmid])

/-- The power-sum identities follow from the cap conditions and the trace
compression of braid sandwiches. The equations are proved for the displayed
contracted minors, with their scalar normalizations. -/
theorem TopContraction.quantumNewton (h : TopContraction q r p eval)
    (s : ℕ → A)
    (compress : ∀ k Y, eval (braidSymmetrizer r p (r 0 ^ k) * Y) = s k * eval Y)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0) {i : ℕ}
    (hi : 0 < i) (hip : i ≤ p) :
    QuantumNewton q s (fun j => if j = 0 then 1 else
      minorNormalization q p j • eval (ascending r 0 j ^ j)) i := by
  let σ (j : ℕ) : A := if j = 0 then 1 else minorNormalization q p j • eval (ascending r 0 j ^ j)
  let c (j : ℕ) : A := eval (r 0 ^ (i - j) * ascending r 0 j ^ j)
  have hd : NewtonContractions q p s σ c i := by
    constructor
    · simp [σ]
    · have hs := (compress i 1).symm
      rw [mul_one, h.unit, mul_one, h.symmetrizer_eval] at hs
      rw [hs, minorNormalization_one q (hi.trans_le hip) hweight]
      dsimp only [c]
      rw [show ascending r 0 1 ^ 1 = r 0 by simp [ascending], ← pow_succ,
        Nat.sub_add_cancel hi]
    · simp [σ, hi.ne', c]
    · intro j hj hji
      have hdecomp := h.symmetrizer_mul_power braid far reflection (hji.trans_le hip) (r 0 ^ (i - j))
      rw [compress] at hdecomp
      have hnext : r 0 ^ (i - j) * ascending r 1 j * ascending r 0 (j + 1) ^ j =
          r 0 ^ (i - (j + 1)) * ascending r 0 (j + 1) ^ (j + 1) := by
        have hsub : i - j = (i - (j + 1)) + 1 := by omega
        have hasc : r 0 * ascending r 1 j = ascending r 0 (j + 1) := rfl
        rw [hsub, pow_succ, mul_assoc (r 0 ^ (i - (j + 1))), hasc, mul_assoc, ← pow_succ']
      rw [hnext] at hdecomp
      simp only [σ, hj.ne', ite_false, mul_smul_comm, hdecomp, smul_add, smul_smul, c]
  exact hd.newton hi hip hweight

end Contractions

end QuantumCharacteristicIdentities
