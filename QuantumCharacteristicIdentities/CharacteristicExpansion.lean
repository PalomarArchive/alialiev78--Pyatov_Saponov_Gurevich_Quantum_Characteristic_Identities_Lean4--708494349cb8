module

public import QuantumCharacteristicIdentities.CharacteristicWord
public import QuantumCharacteristicIdentities.CharacteristicCoefficients
public import QuantumCharacteristicIdentities.BraidWord
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Parity

/-!
# Expansion of the contracted characteristic word

The expansion selects a shifted scalar or an `L` from each factor.
After contraction, the braid words with the same number of copies of `L`
have a common value. Their weights are coefficients of the scalar
polynomial of geometric shifts.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Polynomial Hecke
open scoped BigOperators Polynomial

private def binarySum {B : Type*} [AddMonoid B] (f : List Bool → B) : ℕ → B
  | 0 => f []
  | d + 1 => binarySum (fun bits => f (true :: bits)) d + binarySum (fun bits => f (false :: bits)) d

private theorem binarySum_congr {B : Type*} [AddMonoid B] {f g : List Bool → B} {d : ℕ}
    (h : ∀ b, b.length = d → f b = g b) : binarySum f d = binarySum g d := by
  induction d generalizing f g with
  | zero => exact h [] rfl
  | succ d ih =>
    simp only [binarySum]
    rw [ih (fun b hb => h (true :: b) (by simp [hb])),
      ih (fun b hb => h (false :: b) (by simp [hb]))]

private theorem binarySum_hom {B D : Type*} [AddMonoid B] [AddMonoid D]
    (H : B →+ D) (f : List Bool → B) (d : ℕ) :
    H (binarySum f d) = binarySum (fun bits => H (f bits)) d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [binarySum, map_add, ih]

private theorem binarySum_finset_sum {B I : Type*} [AddCommMonoid B]
    (s : Finset I) (f : I → List Bool → B) (d : ℕ) :
    binarySum (fun bits => ∑ i ∈ s, f i bits) d = ∑ i ∈ s, binarySum (f i) d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [binarySum, ih, Finset.sum_add_distrib]

private def shiftIndexSum (a : ℕ) : List Bool → ℕ
  | [] => 0
  | true :: bits => shiftIndexSum (a + 1) bits
  | false :: bits => a + shiftIndexSum (a + 1) bits

private theorem bitCount_add (bits : List Bool) : bits.count true + bits.count false = bits.length := by
  induction bits with
  | nil => simp
  | cons b bits ih => cases b <;> simp <;> omega

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem scalarWord_eq_binarySum (z : K) (a d : ℕ) :
    word (fun i => X + C (z ^ i)) a d =
      binarySum (fun b => monomial (b.count true) (z ^ shiftIndexSum a b)) d := by
  induction d generalizing a with
  | zero => simp [word, binarySum, shiftIndexSum, monomial_zero_left]
  | succ d ih =>
    rw [word_succ, add_mul, ih, binarySum]
    have htrue := binarySum_hom (AddMonoidHom.mulLeft (X : K[X]))
      (fun b => monomial (b.count true) (z ^ shiftIndexSum (a + 1) b)) d
    have hfalse := binarySum_hom (AddMonoidHom.mulLeft (C (z ^ a)))
      (fun b => monomial (b.count true) (z ^ shiftIndexSum (a + 1) b)) d
    simp only [AddMonoidHom.coe_mulLeft] at htrue hfalse
    rw [htrue, hfalse]
    simp only [X_mul_monomial, C_mul_monomial, List.count_cons_self,
      List.count_cons_of_ne Bool.false_ne_true, shiftIndexSum, pow_add]

private theorem word_eq_prod_range {D : Type*} [CommRing D] (f : ℕ → D) (d : ℕ) :
    word f 0 d = ∏ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ d ih => rw [word_succ_right, ih, Finset.prod_range_succ, Nat.zero_add]

private theorem scalarWord_coeff_eq_binarySum (q : K) (p j : ℕ) :
    (geometricShiftPolynomial q p).coeff j =
      binarySum (fun b => (monomial (b.count true) ((q ^ 2) ^ shiftIndexSum 0 b)).coeff j) p := by
  have h := scalarWord_eq_binarySum (q ^ 2) 0 p
  rw [word_eq_prod_range, ← geometricShiftPolynomial] at h
  exact (congrArg (fun P : K[X] => P.coeff j) h).trans
    (binarySum_hom (lcoeff K j).toAddMonoidHom _ _)

variable {z : K} {n : ℕ}

private theorem characteristicWord_eq_binarySum (s : System K A z n) (L : A)
    (x : Subring.center A) (a d : ℕ) :
    word (characteristicFactor s L x) a d =
      binarySum (fun b => (-(x : A)) ^ b.count false *
        (z ^ shiftIndexSum a b • characteristicBinaryWord s L b)) d := by
  have hc (M : A) (k : ℕ) : Commute M ((-(x : A)) ^ k) :=
    ((show Commute M (x : A) from Subring.mem_center_iff.mp x.property M).neg_right).pow_right k
  induction d generalizing a with
  | zero => simp [binarySum, shiftIndexSum]
  | succ d ih =>
    let S := chain s.T 0 n
    have hF : characteristicFactor s L x a = L * S + ((-(x : A)) * (z ^ a • S)) := by
      rw [characteristicFactor, characteristicShift, sub_mul]
      simp only [S, sub_eq_add_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_neg]
    rw [word_succ, hF, add_mul, ih, binarySum]
    let f := fun b : List Bool => (-(x : A)) ^ b.count false *
      (z ^ shiftIndexSum (a + 1) b • characteristicBinaryWord s L b)
    change L * S * binarySum f d + (-(x : A) * (z ^ a • S)) * binarySum f d = _
    have h₁ := binarySum_hom (AddMonoidHom.mulLeft (L * S)) f d
    have h₂ := binarySum_hom (AddMonoidHom.mulLeft ((-(x : A)) * (z ^ a • S))) f d
    simp only [AddMonoidHom.coe_mulLeft] at h₁ h₂
    rw [h₁, h₂]
    congr 1
    · apply binarySum_congr
      intro b _
      dsimp [f]
      rw [← mul_assoc, (hc (L * S) (b.count false)).eq, mul_assoc, mul_smul_comm]
      simp only [characteristicBinaryWord_cons, shiftIndexSum, List.count_cons_of_ne (show true ≠ false by decide),
        ↓reduceIte, S]
    · apply binarySum_congr
      intro b _
      dsimp [f]
      rw [mul_assoc, ← mul_assoc (z ^ a • S), (hc (z ^ a • S) (b.count false)).eq,
        mul_assoc ((-(x : A)) ^ b.count false), ← mul_assoc (-(x : A)), ← pow_succ']
      simp only [characteristicBinaryWord_cons, shiftIndexSum, List.count_cons_self,
        Bool.false_eq_true, ↓reduceIte, one_mul, smul_mul_assoc, mul_smul_comm,
        smul_smul, pow_add, S, mul_comm (z ^ shiftIndexSum (a + 1) b) (z ^ a)]

private theorem binary_compression_expansion (q : K) (s : System K A (q ^ 2) n)
    {L : A} (x : Subring.center A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    {v u : A} (hv : ∀ i, i < n → v * s.T i = v) (hu : ∀ i, i < n → s.T i * u = u) :
    v * word (characteristicFactor s L x) 0 (n + 1) * u =
      ∑ j ∈ Finset.range (n + 2), (-(x : A)) ^ (n + 1 - j) *
        ((geometricShiftPolynomial q (n + 1)).coeff j • (v * (L * chain s.T 0 n) ^ j * u)) := by
  let F := fun b : List Bool => (-(x : A)) ^ b.count false *
    ((q ^ 2) ^ shiftIndexSum 0 b • characteristicBinaryWord s L b)
  let contract : A →+ A := (AddMonoidHom.mulRight u).comp (AddMonoidHom.mulLeft v)
  let term (j : ℕ) : K →+ A :=
    { toFun := fun c => (-(x : A)) ^ (n + 1 - j) * (c • (v * (L * chain s.T 0 n) ^ j * u))
      map_zero' := by simp
      map_add' := by intro a b; rw [add_smul, mul_add] }
  let coeff (b : List Bool) (j : ℕ) :=
    (monomial (b.count true) ((q ^ 2) ^ shiftIndexSum 0 b)).coeff j
  change contract (word (characteristicFactor s L x) 0 (n + 1)) =
    ∑ j ∈ Finset.range (n + 2), term j ((geometricShiftPolynomial q (n + 1)).coeff j)
  rw [characteristicWord_eq_binarySum, binarySum_hom]
  calc
    binarySum (fun b => contract (F b)) (n + 1) =
        binarySum (fun b => ∑ j ∈ Finset.range (n + 2), term j (coeff b j)) (n + 1) := by
      apply binarySum_congr
      intro b hb
      have hbt : b.count true ∈ Finset.range (n + 2) := by
        have h := bitCount_add b
        exact Finset.mem_range.mpr (by omega)
      have hbf : b.count false = n + 1 - b.count true := by have h := bitCount_add b; omega
      rw [Finset.sum_eq_single (b.count true)]
      · have hc : Commute v ((-(x : A)) ^ b.count false) :=
          ((show Commute v (x : A) from Subring.mem_center_iff.mp x.property v).neg_right).pow_right _
        change v * ((-(x : A)) ^ b.count false *
          ((q ^ 2) ^ shiftIndexSum 0 b • characteristicBinaryWord s L b)) * u = term (b.count true) _
        rw [← mul_assoc, hc.eq, mul_assoc, mul_assoc, smul_mul_assoc, mul_smul_comm,
          ← mul_assoc v, characteristicBinaryWord_compressed s hL hv hu b (by omega)]
        simp only [term, coeff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_monomial,
          ↓reduceIte, hbf]
      · intro j _ hj
        simp [coeff, coeff_monomial, Ne.symm hj]
      · exact fun h => (h hbt).elim
    _ = _ := by
      rw [binarySum_finset_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [scalarWord_coeff_eq_binarySum, binarySum_hom]

private theorem contracted_power_shrink (s : System K A z n) (L : A) {u : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) (hu : ∀ i, i < n → s.T i * u = u) {j : ℕ} (hj : j ≤ n + 1) :
    (L * chain s.T 0 n) ^ j * u = (L * chain s.T 0 (j - 1)) ^ j * u := by
  let r : ℕ → A := fun k => if k = 0 then L else s.T (k - 1)
  have hpos (k : ℕ) : r (k + 1) = s.T k := by simp [r]
  have hasc (k : ℕ) (a : ℕ) : BraidWord.ascending r (a + 1) k = word s.T a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [BraidWord.ascending, hpos, word_succ, ih]
  have hascz (k : ℕ) : BraidWord.ascending r 0 (k + 1) = L * chain s.T 0 k := by
    rw [BraidWord.ascending, hasc]
    simp [r, chain]
  have hdesc (a d : ℕ) (ha : 0 < a) (hd : a + d ≤ n + 1) :
      BraidWord.descending r a d * u = u := by
    induction d generalizing a with
    | zero => simp [BraidWord.descending]
    | succ d ih =>
      have hr : r a * u = u := by
        have hra : r a = s.T (a - 1) := by simp [r, Nat.ne_of_gt ha]
        rw [hra, hu _ (by omega)]
      rw [BraidWord.descending, mul_assoc, hr, ih (a + 1) (by omega) (by omega)]
  have hshrink (a : ℕ) (hja : j ≤ a + 1) (han : a ≤ n) :
      BraidWord.ascending r 0 (a + 1) ^ j * u = BraidWord.ascending r 0 (j - 1 + 1) ^ j * u := by
    induction a with
    | zero =>
      have h : j - 1 + 1 = 0 + 1 := by omega
      rw [h]
    | succ a ih =>
      by_cases he : j = a + 2
      · rw [show j - 1 + 1 = (a + 1) + 1 by omega]
      · have hbraid (k : ℕ) (hk : 0 < k) (hk' : k < a + 1) :
            r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1) := by
          simpa only [show r k = s.T (k - 1) by simp [r, Nat.ne_of_gt hk], hpos,
            show k - 1 + 1 = k by omega] using s.braid (k - 1) (by omega)
        have hfar (k l : ℕ) (hkl : k + 1 < l) (hl : l ≤ a + 1) : Commute (r k) (r l) := by
          have hr : r l = s.T (l - 1) := by simp [r, show l ≠ 0 by omega]
          rw [hr]
          cases k with
          | zero =>
            -- The zeroth letter is `L`, so this is the distant leg relation.
            change Commute L (s.T (l - 1))
            exact (hL _ (by omega) (by omega)).symm
          | succ k => rw [hpos]; exact s.distant _ _ (by omega) (by omega)
        rw [BraidWord.ascending_pow_eq_bounded r hbraid hfar (show j ≤ a + 1 by omega), mul_assoc,
          hdesc _ _ (by omega) (by omega), ih (by omega) (by omega)]
  rw [← hascz, ← hascz]
  exact hshrink n hj le_rfl

/-- The coefficient in (2.16) and (3.8) is an alternating contraction of
its smaller braid block, with the paper's Gaussian normalization. -/
theorem paperCharacteristicWord_compressed_expansion (q : K) (hq : q ≠ 0)
    (s : System K A (q ^ 2) n) {L : A} (x : Subring.center A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hweight : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0)
    {v u : A} (hv : ∀ i, i < n → v * s.T i = v) (hu : ∀ i, i < n → s.T i * u = u) :
    v * paperCharacteristicWord q s L x * u =
      ∑ j ∈ Finset.range (n + 2), (-(x : A)) ^ (n + 1 - j) *
        (minorNormalization q (n + 1) j •
          (v * (L * chain (s.originalGenerator q) 0 (j - 1)) ^ j * u)) := by
  have hchain (j : ℕ) : chain s.T 0 j = (-q) ^ j • chain (s.originalGenerator q) 0 j := by
    simp only [chain, Nat.sub_zero]
    rw [← word_scaled]
    exact word_congr (fun i _ _ => (s.smul_originalGenerator q hq i).symm)
  have hpow (j : ℕ) : (L * chain s.T 0 (j - 1)) ^ j =
      q ^ (j * (j - 1)) • (L * chain (s.originalGenerator q) 0 (j - 1)) ^ j := by
    rw [hchain, mul_smul_comm, smul_pow, ← pow_mul, Nat.mul_comm (j - 1) j,
      (Nat.even_mul_pred_self j).neg_pow]
  have houter : ((-q)⁻¹ ^ n) ^ (n + 1) = (q ^ ((n + 1) * n))⁻¹ := by
    rw [← pow_mul, inv_neg, (Nat.even_mul_succ_self n).neg_pow, inv_pow, Nat.mul_comm]
  rw [paperCharacteristicWord_eq_smul, houter, mul_smul_comm, smul_mul_assoc,
    binary_compression_expansion q s x hL hv hu, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsmall : v * (L * chain s.T 0 n) ^ j * u =
      q ^ (j * (j - 1)) • (v * (L * chain (s.originalGenerator q) 0 (j - 1)) ^ j * u) := by
    rw [mul_assoc, contracted_power_shrink s L hL hu hj', ← mul_assoc,
      hpow, mul_smul_comm, smul_mul_assoc]
  have hscalar := geometricShiftPolynomial_coeff_mul_power q hq hj' hweight
  rw [Nat.add_sub_cancel] at hscalar
  rw [hsmall, smul_smul, hscalar, mul_smul_comm, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul, ← mul_smul_comm]

end QuantumCharacteristicIdentities
