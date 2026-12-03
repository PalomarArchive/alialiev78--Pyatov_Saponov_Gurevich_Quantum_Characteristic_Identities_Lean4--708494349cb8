module

public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Nat.Defs

/-! # Braid-word rearrangement in the Newton calculation

The rearrangement following (3.5) in Gurevich–Pyatov–Saponov is a word identity
in a monoid. The zeroth letter is `L`, so a braid relation at index zero
is neither needed nor assumed.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.BraidWord

variable {M : Type*} [Monoid M]

/-- The product of `n` consecutive letters starting at `a`, in increasing order. -/
def ascending (r : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => 1
  | n + 1 => r a * ascending r (a + 1) n

/-- The product of `n` consecutive letters starting at `a`, in decreasing order. -/
def descending (r : ℕ → M) (a : ℕ) : ℕ → M
  | 0 => 1
  | n + 1 => descending r (a + 1) n * r a

theorem ascending_split (r : ℕ → M) (a m n : ℕ) :
    ascending r a (m + n) = ascending r a m * ascending r (a + m) n := by
  induction m generalizing a with
  | zero => simp [ascending]
  | succ m ih =>
    rw [Nat.succ_add, ascending, ascending, ih]
    have hindex : a + 1 + m = a + (m + 1) := by omega
    rw [hindex, mul_assoc]

theorem descending_split (r : ℕ → M) (a m n : ℕ) :
    descending r a (m + n) = descending r (a + m) n * descending r a m := by
  induction m generalizing a with
  | zero => simp [descending]
  | succ m ih =>
    rw [Nat.succ_add, descending, descending, ih]
    have hindex : a + 1 + m = a + (m + 1) := by omega
    rw [hindex, mul_assoc]

/-- A letter commuting with all factors commutes with the ascending product. -/
theorem commute_ascending (r : ℕ → M) (x : M) (a n : ℕ)
    (h : ∀ j, a ≤ j → j < a + n → Commute x (r j)) : Commute x (ascending r a n) := by
  induction n generalizing a with
  | zero => exact Commute.one_right _
  | succ n ih =>
    exact (h a (by omega) (by omega)).mul_right (ih (a + 1) (fun j hj hj' =>
      h j (by omega) (by omega)))

/-- A letter commuting with all factors commutes with the descending product. -/
theorem commute_descending (r : ℕ → M) (x : M) (a n : ℕ)
    (h : ∀ j, a ≤ j → j < a + n → Commute x (r j)) : Commute x (descending r a n) := by
  induction n generalizing a with
  | zero => exact Commute.one_right _
  | succ n ih =>
    exact (ih (a + 1) (fun j hj hj' => h j (by omega) (by omega))).mul_right
      (h a (by omega) (by omega))

/-- Straighten a descending string followed by the ascending string on the
same letters with one additional lower letter. -/
theorem shuffle_bounded (r : ℕ → M) (a n : ℕ) (ha : 0 < a)
    (braid : ∀ k, 0 < k → k < a + n →
      r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l ≤ a + n → Commute (r k) (r l)) :
    descending r (a + 1) n * ascending r a (n + 1) =
      ascending r a n * descending r a (n + 1) := by
  induction n generalizing a with
  | zero => simp [ascending, descending]
  | succ n ih =>
    let d := descending r (a + 1 + 1) n
    let u := ascending r (a + 1 + 1) n
    have hleft : Commute (r a) d :=
      commute_descending r (r a) _ n fun j hj hj' => far a j (by omega) (by omega)
    have hright : Commute (r a) u :=
      commute_ascending r (r a) _ n fun j hj hj' => far a j (by omega) (by omega)
    change (d * r (a + 1)) * (r a * (r (a + 1) * u)) = _
    calc
      _ = d * (r (a + 1) * r a * r (a + 1)) * u := by simp only [mul_assoc]
      _ = (d * r a) * r (a + 1) * (r a * u) := by
        rw [← braid a ha (by omega)]
        simp only [mul_assoc]
      _ = (r a * d) * r (a + 1) * (u * r a) := by
        rw [← hleft.eq, hright.eq]
      _ = r a * (descending r (a + 1 + 1) n * ascending r (a + 1) (n + 1)) * r a := by
        simp only [d, u, ascending, mul_assoc]
      _ = _ := by
        rw [ih (a + 1) (by omega) (fun k hk hk' => braid k hk (by omega))
          (fun k l hkl hl => far k l hkl (by omega))]
        simp only [ascending, descending, mul_assoc]

theorem shuffle (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l)) (a n : ℕ) (ha : 0 < a) :
    descending r (a + 1) n * ascending r a (n + 1) =
      ascending r a n * descending r a (n + 1) :=
  shuffle_bounded r a n ha (fun k hk _ => braid k hk) (fun k l hkl _ => far k l hkl)

private theorem shuffle_tail (r : ℕ → M) (a n : ℕ) (ha : 0 < a)
    (braid : ∀ k, 0 < k → k < a + n →
      r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l ≤ a + n → Commute (r k) (r l)) :
    descending r (a + 1) n * ascending r 0 (a + (n + 1)) =
      ascending r 0 (a + n) * descending r a (n + 1) := by
  rw [ascending_split r 0 a (n + 1), ascending_split r 0 a n, Nat.zero_add]
  have hcomm : Commute (ascending r 0 a) (descending r (a + 1) n) := by
    apply commute_descending
    intro j hj hj'
    symm
    exact commute_ascending r (r j) 0 a fun k _ hk => (far k j (by omega) (by omega)).symm
  rw [← mul_assoc, ← hcomm.eq, mul_assoc, shuffle_bounded r a n ha braid far, ← mul_assoc]

theorem ascending_pow_eq_bounded (r : ℕ → M) {j m : ℕ}
    (braid : ∀ k, 0 < k → k < j →
      r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l ≤ j → Commute (r k) (r l)) (hm : m ≤ j) :
    ascending r 0 (j + 1) ^ m = ascending r 0 j ^ m * descending r (j + 1 - m) m := by
  induction m with
  | zero => simp [descending]
  | succ m ih =>
    have htail := shuffle_tail r (j - m) m (by omega)
      (fun k hk hk' => braid k hk (by omega)) (fun k l hkl hl => far k l hkl (by omega))
    have h1 : j - m + (m + 1) = j + 1 := by omega
    have h2 : j - m + m = j := by omega
    have h3 : j - m + 1 = j + 1 - m := by omega
    have h4 : j + 1 - (m + 1) = j - m := by omega
    rw [h1, h2, h3] at htail
    rw [pow_succ, ih (by omega), mul_assoc, htail, pow_succ, mul_assoc, h4]

theorem ascending_pow_eq (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l)) {j m : ℕ} (hm : m ≤ j) :
    ascending r 0 (j + 1) ^ m = ascending r 0 j ^ m * descending r (j + 1 - m) m :=
  ascending_pow_eq_bounded r (fun k hk _ => braid k hk) (fun k l hkl _ => far k l hkl) hm

/-- The Newton rearrangement uses only generators through index `j`. -/
theorem newton_word_identity_bounded (r : ℕ → M) (j : ℕ)
    (braid : ∀ k, 0 < k → k < j →
      r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l ≤ j → Commute (r k) (r l)) :
    ascending r 0 j ^ j * descending r 1 j = ascending r 0 (j + 1) ^ j := by
  simpa [Nat.add_sub_cancel_left] using (ascending_pow_eq_bounded r braid far (Nat.le_refl j)).symm

/-- The exact word identity following (3.5). With `r 0 = L`, its two sides
are `(L R₁⋯Rⱼ₋₁)^j (Rⱼ⋯R₁)` and `(L R₁⋯Rⱼ)^j`. -/
theorem newton_word_identity (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l)) (j : ℕ) :
    ascending r 0 j ^ j * descending r 1 j = ascending r 0 (j + 1) ^ j := by
  simpa [Nat.add_sub_cancel_left] using (ascending_pow_eq r braid far (Nat.le_refl j)).symm

/-- The conjugated generator `Rₙ⋯R₁ L R₁⋯Rₙ`, indexed from zero. -/
def conjugated (r : ℕ → M) : ℕ → M
  | 0 => r 0
  | n + 1 => r (n + 1) * conjugated r n * r (n + 1)

private theorem descending_succ_last (r : ℕ → M) (a n : ℕ) :
    descending r a (n + 1) = r (a + n) * descending r a n := by
  induction n generalizing a with
  | zero => simp [descending]
  | succ n ih =>
    rw [descending, ih, descending, mul_assoc]
    congr 2
    omega

private theorem conjugated_eq (r : ℕ → M) (n : ℕ) :
    conjugated r n = descending r 1 n * ascending r 0 (n + 1) := by
  induction n with
  | zero => simp [conjugated, descending, ascending]
  | succ n ih =>
    rw [conjugated, ih, descending_succ_last, ascending_split r 0 (n + 1) 1]
    simp [ascending, mul_assoc, Nat.add_comm]

private theorem commute_conjugated_low (r : ℕ → M)
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l)) (n k : ℕ) (hk : n + 1 < k) :
    Commute (r k) (conjugated r n) := by
  induction n with
  | zero => exact (far 0 k hk).symm
  | succ n ih =>
    have h := (far (n + 1) k hk).symm
    exact (h.mul_right (ih (by omega))).mul_right h

private theorem reflection_lift {s t x : M}
    (hbraid : t * s * t = s * t * s) (hcomm : Commute t x)
    (hreflection : s * x * s * x = x * s * x * s) :
    t * (s * x * s) * t * (s * x * s) = (s * x * s) * t * (s * x * s) * t := by
  calc
    _ = t * s * x * (s * t * s) * x * s := by simp only [mul_assoc]
    _ = ((t * s) * (x * t)) * s * (t * x) * s := by
      rw [← hbraid]
      simp only [mul_assoc]
    _ = ((t * s) * (t * x)) * s * (x * t) * s :=
      congrArg₂ (fun u v => ((t * s) * u) * s * v * s) hcomm.eq.symm hcomm.eq
    _ = (t * s * t) * (x * s * x) * t * s := by simp only [mul_assoc]
    _ = s * t * (s * x * s * x) * t * s := by
      rw [hbraid]
      simp only [mul_assoc]
    _ = (s * (t * x)) * s * x * (s * t * s) := by
      rw [hreflection]
      simp only [mul_assoc]
    _ = s * x * t * s * (x * t) * s * t := by
      rw [hcomm.eq, ← hbraid]
      simp only [mul_assoc]
    _ = (s * x) * (t * s * t) * x * s * t := by
      rw [← hcomm.eq]
      simp only [mul_assoc]
    _ = _ := by rw [hbraid]; simp only [mul_assoc]

private theorem conjugated_reflection (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l))
    (reflection : r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1) (n : ℕ) :
    r (n + 1) * conjugated r n * r (n + 1) * conjugated r n =
      conjugated r n * r (n + 1) * conjugated r n * r (n + 1) := by
  induction n with
  | zero => exact reflection
  | succ n ih =>
    exact reflection_lift (braid (n + 1) (by omega)).symm
      (commute_conjugated_low r far n (n + 1 + 1) (by omega)) ih

private theorem commute_conjugated_high (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l))
    (n k : ℕ) (hk : 0 < k) (hkn : k < n) : Commute (r k) (conjugated r n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k < n
    · have houter := far k (n + 1) (by omega)
      exact (houter.mul_right (ih h)).mul_right houter
    · have hkn' : k = n := by omega
      subst n
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      let a := r (j + 1)
      let b := r (j + 1 + 1)
      let c := conjugated r j
      have hbc : Commute b c := commute_conjugated_low r far j (j + 1 + 1) (by omega)
      have hab : a * b * a = b * a * b := braid (j + 1) (by omega)
      change a * (b * (a * c * a) * b) = (b * (a * c * a) * b) * a
      calc
        _ = (a * b * a) * c * (a * b) := by simp only [mul_assoc]
        _ = (b * a) * (b * c) * (a * b) := by rw [hab]; simp only [mul_assoc]
        _ = b * a * c * (b * a * b) := by rw [hbc.eq]; simp only [mul_assoc]
        _ = _ := by rw [← hab]; simp only [mul_assoc]

private theorem ascending_pow_succ (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l)) (j : ℕ) :
    ascending r 0 (j + 1) ^ (j + 1) = ascending r 0 j ^ j * conjugated r j := by
  rw [pow_succ, ← newton_word_identity r braid far j, mul_assoc, ← conjugated_eq]

/-- The words used for the `j`th quantum minor commute with each braid
generator on its first `j` tensor slots. -/
theorem commute_newton_power (r : ℕ → M)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l))
    (reflection : r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (j k : ℕ) (hk : 0 < k) (hkj : k < j) : Commute (r k) (ascending r 0 j ^ j) := by
  induction j with
  | zero => omega
  | succ n ih =>
    rw [ascending_pow_succ r braid far]
    by_cases hn : k < n
    · exact (ih hn).mul_right (commute_conjugated_high r braid far n k hk hn)
    · have hkn : k = n := by omega
      subst n
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [ascending_pow_succ r braid far, mul_assoc]
      have hpre : Commute (r (m + 1)) (ascending r 0 m) :=
        commute_ascending r _ 0 m fun a _ ha => (far a (m + 1) (by omega)).symm
      have hpair : Commute (r (m + 1)) (conjugated r m * conjugated r (m + 1)) := by
        change r (m + 1) * (conjugated r m * (r (m + 1) * conjugated r m * r (m + 1))) = _
        have hrefl := congrArg (fun x => x * r (m + 1)) (conjugated_reflection r braid far reflection m)
        simpa only [conjugated, mul_assoc] using hrefl
      exact (hpre.pow_right m).mul_right hpair

end QuantumCharacteristicIdentities.BraidWord
