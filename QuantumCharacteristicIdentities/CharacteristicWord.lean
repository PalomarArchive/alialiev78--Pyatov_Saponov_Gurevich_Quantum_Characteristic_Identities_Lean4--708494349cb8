module

public import QuantumCharacteristicIdentities.Antisymmetrizer
import Mathlib.Tactic.Module

/-!
# Shifted reflection factors in the characteristic word

In the normalization `T = -q R` and `z = q²`, the two-factor
commutator has the right factor `T - 1`. This is the local algebraic
identity underlying the characteristic word in both papers.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

section Local

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

private theorem reflection_commutator_expansion (T L : A) (a b : K)
    (h : T * L * T * L = L * T * L * T) :
    T * ((L - a • (1 : A)) * T * (L - b • (1 : A))) -
        ((L - a • (1 : A)) * T * (L - b • (1 : A))) * T =
      (a - b) • (T * L * T) - a • (T * T * L) + b • (L * T * T) := by
  have hr : T * (L * (T * L)) = L * (T * (L * T)) := by simpa only [mul_assoc] using h
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, mul_assoc, hr]
  module

/-- The shifted two-factor product commutes with the reflection generator
modulo a right multiple of `T - 1`. -/
theorem shifted_reflection_commutator (T L : A) (z a : K)
    (hquadratic : T * T = (1 - z) • T + z • (1 : A))
    (hre : T * L * T * L = L * T * L * T) :
    T * ((L - a • (1 : A)) * T * (L - (z * a) • (1 : A))) -
        ((L - a • (1 : A)) * T * (L - (z * a) • (1 : A))) * T =
      (a * (1 - z)) • ((T * L + z • L) * (T - 1)) := by
  rw [reflection_commutator_expansion T L a (z * a) hre]
  rw [mul_assoc L T T, hquadratic]
  simp only [mul_sub, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one, mul_assoc]
  module

end Local

section Characteristic

open Hecke

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {z : K} {n : ℕ}

/-- The shift `L - z^k x` with the polynomial indeterminate represented by
an element of the center. -/
def characteristicShift (L : A) (x : Subring.center A) (z : K) (k : ℕ) : A :=
  L - z ^ k • (x : A)

/-- The successive factors `(L - z^k x) T₀ ⋯ Tₙ₋₁` of the normalized
characteristic word. -/
def characteristicFactor (s : System K A z n) (L : A) (x : Subring.center A) (k : ℕ) : A :=
  characteristicShift L x z k * chain s.T 0 n

private theorem shift_word_across_cycle (s : System K A z n) {a d : ℕ}
    (ha : 0 < a) (h : a + d ≤ n) :
    word s.T a d * chain s.T 0 n = chain s.T 0 n * word s.T (a - 1) d := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [word_succ, mul_assoc, ih (a := a + 1) (by omega) (by omega), ← mul_assoc,
      s.move_inside_chain ha (by omega) le_rfl, mul_assoc, word_succ,
      show a + 1 - 1 = a by omega, show a - 1 + 1 = a by omega]

private theorem first_moves_across_double_cycle (s : System K A z n) (hn : 0 < n) :
    s.T 0 * (chain s.T 1 n * chain s.T 0 n) =
      (chain s.T 1 n * chain s.T 0 n) * s.T (n - 1) := by
  have htail : chain s.T 1 n * chain s.T 0 n = chain s.T 0 n * chain s.T 0 (n - 1) := by
    simpa only [chain, Nat.sub_zero, Nat.sub_self] using
      (shift_word_across_cycle s (a := 1) (d := n - 1) (by omega) (by omega))
  calc
    s.T 0 * (chain s.T 1 n * chain s.T 0 n) = chain s.T 0 n * chain s.T 0 n := by
      rw [← mul_assoc, ← chain_step s.T hn]
    _ = (chain s.T 1 n * chain s.T 0 n) * s.T (n - 1) := by
      rw [htail, mul_assoc, ← chain_step_right s.T hn]

private theorem commute_characteristicShift (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) (x : Subring.center A)
    {i : ℕ} (hi : 0 < i) (hin : i < n) (k : ℕ) :
    Commute (s.T i) (characteristicShift L x z k) := by
  have hx := (Subring.mem_center_iff.mp x.property) (s.T i)
  change s.T i * (L - z ^ k • (x : A)) = (L - z ^ k • (x : A)) * s.T i
  rw [mul_sub, sub_mul, (hL i hi hin).eq, mul_smul_comm, smul_mul_assoc, hx]

private theorem commute_characteristicShift_word (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) (x : Subring.center A)
    {a d : ℕ} (ha : 0 < a) (h : a + d ≤ n) (k : ℕ) :
    Commute (word s.T a d) (characteristicShift L x z k) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [word_succ]
    exact (commute_characteristicShift s hL x ha (by omega) k).mul_left
      (ih (a := a + 1) (by omega) (by omega))

private theorem move_across_factor (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) (x : Subring.center A)
    {i : ℕ} (hi : 0 < i) (hin : i < n) (k : ℕ) :
    s.T i * characteristicFactor s L x k = characteristicFactor s L x k * s.T (i - 1) := by
  unfold characteristicFactor
  rw [← mul_assoc, (commute_characteristicShift s hL x hi hin k).eq, mul_assoc,
    s.move_inside_chain hi hin le_rfl, ← mul_assoc]

private theorem central_shifted_reflection (s : System K A z n) {L : A}
    (hn : 0 < n) (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    (x : Subring.center A) (k : ℕ) :
    ∃ E : A, s.T 0 * (characteristicShift L x z k * s.T 0 * characteristicShift L x z (k + 1)) =
      (characteristicShift L x z k * s.T 0 * characteristicShift L x z (k + 1)) * s.T 0 +
        E * (s.T 0 - 1) := by
  let Z : Subring.center A := ⟨algebraMap K A z,
    Subring.mem_center_iff.mpr fun b => (Algebra.commutes z b).symm⟩
  have hz (b : A) : Z • b = z • b := by rw [Algebra.smul_def z]; rfl
  have hg (j : ℕ) : (Z ^ j * x) • (1 : A) = z ^ j • (x : A) := by
    change ((algebraMap K A z) ^ j * (x : A)) * 1 = _
    rw [mul_one, Algebra.smul_def (z ^ j), map_pow]
  have hq : s.T 0 * s.T 0 = (1 - Z) • s.T 0 + Z • (1 : A) := by
    simpa only [sub_smul, one_smul, hz] using s.quadratic 0 hn
  have he := shifted_reflection_commutator (s.T 0) L Z (Z ^ k * x) hq hre
  have hnext : Z * (Z ^ k * x) = Z ^ (k + 1) * x := by rw [← mul_assoc, pow_succ']
  simp only [hnext, hg] at he
  refine ⟨((Z ^ k * x) * (1 - Z)) • (s.T 0 * L + Z • L), ?_⟩
  simpa only [characteristicShift, smul_mul_assoc, add_comm] using sub_eq_iff_eq_add.mp he

private theorem move_across_first_two_factors (s : System K A z n) {L : A}
    (hn : 0 < n) (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    (x : Subring.center A) (k : ℕ) :
    ∃ E : A, s.T 0 * (characteristicFactor s L x k * characteristicFactor s L x (k + 1)) =
      (characteristicFactor s L x k * characteristicFactor s L x (k + 1)) * s.T (n - 1) +
        E * (s.T (n - 1) - 1) := by
  let S := chain s.T 0 n
  let Q := chain s.T 1 n * S
  let P := characteristicShift L x z k * s.T 0 * characteristicShift L x z (k + 1)
  have hcomm : Commute (chain s.T 1 n) (characteristicShift L x z (k + 1)) :=
    commute_characteristicShift_word s hL x (a := 1) (d := n - 1) (by omega) (by omega) _
  have hP : characteristicFactor s L x k * characteristicFactor s L x (k + 1) = P * Q := by
    unfold characteristicFactor P Q S
    conv_lhs => rw [chain_step s.T hn]
    simp only [mul_assoc]
    rw [← mul_assoc (chain s.T 1 n), hcomm.eq, mul_assoc, ← chain_step s.T hn]
  obtain ⟨E, hE⟩ := central_shifted_reflection s hn hre x k
  change s.T 0 * P = P * s.T 0 + E * (s.T 0 - 1) at hE
  have hQ : s.T 0 * Q = Q * s.T (n - 1) := first_moves_across_double_cycle s hn
  refine ⟨E * Q, ?_⟩
  rw [hP, ← mul_assoc, hE, add_mul]
  simp only [mul_assoc, sub_mul, mul_sub, mul_one, hQ]

private theorem suffix_eigen (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) (x : Subring.center A)
    {u : A} (hu : ∀ i, i < n → s.T i * u = u) {i d : ℕ} (hi : i < n) (hd : d ≤ i)
    (k : ℕ) : s.T i * (word (characteristicFactor s L x) k d * u) =
      word (characteristicFactor s L x) k d * u := by
  induction d generalizing i k with
  | zero => simpa using hu i hi
  | succ d ih =>
    rw [word_succ, mul_assoc, ← mul_assoc (s.T i), move_across_factor s hL x (by omega) hi,
      mul_assoc, ih (i := i - 1) (by omega) (by omega)]

private theorem shifted_word_eigen (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    (x : Subring.center A) {u : A} (hu : ∀ i, i < n → s.T i * u = u)
    {i d : ℕ} (hd : i + 2 ≤ d) (hdn : d ≤ n + 1) (k : ℕ) :
    s.T i * (word (characteristicFactor s L x) k d * u) =
      word (characteristicFactor s L x) k d * u := by
  induction i generalizing d k with
  | zero =>
    have hde : d = (d - 2) + 1 + 1 := by omega
    obtain ⟨E, hE⟩ := move_across_first_two_factors s (by omega) hL hre x k
    let F := characteristicFactor s L x
    let v := word F (k + 1 + 1) (d - 2) * u
    have hs : s.T (n - 1) * v = v :=
      suffix_eigen s hL x hu (i := n - 1) (d := d - 2) (by omega) (by omega) (k + 1 + 1)
    have hp : word F k d * u = (F k * F (k + 1)) * v := by
      conv_lhs => rw [hde, word_succ, word_succ]
      simp only [v, mul_assoc]
    change s.T 0 * (word F k d * u) = word F k d * u
    change s.T 0 * (F k * F (k + 1)) = (F k * F (k + 1)) * s.T (n - 1) +
      E * (s.T (n - 1) - 1) at hE
    rw [hp, ← mul_assoc, hE]
    simp only [add_mul, mul_assoc, sub_mul, hs, one_mul, sub_self, mul_zero, add_zero]
  | succ i ih =>
    have hde : d = (d - 1) + 1 := by omega
    rw [hde, word_succ, mul_assoc, ← mul_assoc (s.T (i + 1)),
      move_across_factor s hL x (by omega) (by omega), mul_assoc,
      show i + 1 - 1 = i by omega, ih (by omega) (by omega)]

/-- The normalized characteristic word preserves the simultaneous sign
eigenspace. This is the transport step in (2.14)–(2.15) of the 1995 paper
and (3.7) of the 1997 paper. It holds for any central substitution
for the indeterminate, including the formal polynomial indeterminate. -/
theorem characteristicWord_preserves_sign (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    (x : Subring.center A) {u : A} (hu : ∀ i, i < n → s.T i * u = u)
    {i : ℕ} (hi : i < n) (k : ℕ) :
    s.T i * (word (characteristicFactor s L x) k (n + 1) * u) =
      word (characteristicFactor s L x) k (n + 1) * u :=
  shifted_word_eigen s hL hre x hu (by omega) le_rfl k

/-- The selected product in the proof of the characteristic identity, in
the papers' original braid generators. -/
def paperCharacteristicWord (q : K) (s : System K A (q ^ 2) n)
    (L : A) (x : Subring.center A) : A :=
  word (fun i => characteristicShift L x (q ^ 2) i * chain (s.originalGenerator q) 0 n) 0 (n + 1)

/-- The factor `B(L,x)` in (2.15) of Pyatov–Saponov. -/
def paperCharacteristicAdjugate (q : K) (s : System K A (q ^ 2) n)
    (L : A) (x : Subring.center A) : A :=
  chain (s.originalGenerator q) 0 n *
    word (fun i => characteristicShift L x (q ^ 2) i * chain (s.originalGenerator q) 0 n) 1 n

theorem paperCharacteristicWord_eq_shift_mul_adjugate (q : K) (s : System K A (q ^ 2) n)
    (L : A) (x : Subring.center A) :
    paperCharacteristicWord q s L x = (L - (x : A)) * paperCharacteristicAdjugate q s L x := by
  simp only [paperCharacteristicWord, paperCharacteristicAdjugate, word_succ, characteristicShift,
    pow_zero, one_smul, mul_assoc]

/-- The original characteristic word is the scalar rescaling of the normalized word. -/
theorem paperCharacteristicWord_eq_smul (q : K) (s : System K A (q ^ 2) n)
    (L : A) (x : Subring.center A) :
    paperCharacteristicWord q s L x = ((-q)⁻¹ ^ n) ^ (n + 1) •
      word (characteristicFactor s L x) 0 (n + 1) := by
  have hfactor (i : ℕ) : characteristicShift L x (q ^ 2) i * chain (s.originalGenerator q) 0 n =
      (-q)⁻¹ ^ n • characteristicFactor s L x i := by
    simp only [characteristicFactor, chain, Nat.sub_zero]
    change characteristicShift L x (q ^ 2) i * word (fun j => (-q)⁻¹ • s.T j) 0 n = _
    rw [word_scaled, mul_smul_comm]
  unfold paperCharacteristicWord
  conv_lhs => rw [word_congr (t₂ := fun i => (-q)⁻¹ ^ n • characteristicFactor s L x i)
    (fun i _ _ => hfactor i)]
  exact word_scaled _ _ _ _

/-- In the original braid-generator convention the full characteristic
word sends a common eigenvector of eigenvalue `-q⁻¹` to another one. -/
theorem paperCharacteristicWord_preserves_sign (q : K) (hq : q ≠ 0)
    (s : System K A (q ^ 2) n) {L : A} (x : Subring.center A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    {u : A} (hu : ∀ i, i < n → s.originalGenerator q i * u = (-q⁻¹) • u)
    {i : ℕ} (hi : i < n) :
    s.originalGenerator q i * (paperCharacteristicWord q s L x * u) =
      (-q⁻¹) • (paperCharacteristicWord q s L x * u) := by
  have hT (i : ℕ) (hi : i < n) : s.T i * u = u := by
    rw [← s.smul_originalGenerator q hq, smul_mul_assoc, hu i hi, smul_smul,
      neg_mul_neg, mul_inv_cancel₀ hq, one_smul]
  rw [paperCharacteristicWord_eq_smul, smul_mul_assoc, System.originalGenerator, smul_mul_assoc,
    mul_smul_comm, characteristicWord_preserves_sign s hL hre x hT hi 0, inv_neg]

/-- Applying the normalized sign projector on the left of the
characteristic word preserves its action on the top alternating component. -/
theorem paperCharacteristicWord_sign_projection (q : K) (s : System K A (q ^ 2) n)
    {L : A} (x : Subring.center A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    (hn : ∀ k < n + 1, geometric (q ^ 2) (k + 1) ≠ 0)
    {u : A} (hu : ∀ i, i < n → s.T i * u = u) :
    antisymmetrizer s.T (q ^ 2) (n + 1) * (paperCharacteristicWord q s L x * u) =
      paperCharacteristicWord q s L x * u := by
  apply antisymmetrizer_mul_of_eigen _ _ hn
  intro i hi
  rw [paperCharacteristicWord_eq_smul, smul_mul_assoc, mul_smul_comm,
    characteristicWord_preserves_sign s hL hre x hu (by omega) 0]

end Characteristic

section BinaryExpansion

open Hecke

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {z : K} {n : ℕ}

/-- A term in the expansion of the characteristic word. Each `true` selects
`L`; each `false` retains only the braid cycle. The scalar factors from the
indeterminate are kept outside this product. -/
def characteristicBinaryWord (s : System K A z n) (L : A) (bits : List Bool) : A :=
  (bits.map fun b => (if b then L else 1) * chain s.T 0 n).prod

@[simp] theorem characteristicBinaryWord_nil (s : System K A z n) (L : A) :
    characteristicBinaryWord s L [] = 1 := rfl

theorem characteristicBinaryWord_cons (s : System K A z n) (L : A) (b : Bool) (bits : List Bool) :
    characteristicBinaryWord s L (b :: bits) =
      ((if b then L else 1) * chain s.T 0 n) * characteristicBinaryWord s L bits := rfl

theorem characteristicBinaryWord_append (s : System K A z n) (L : A) (l m : List Bool) :
    characteristicBinaryWord s L (l ++ m) = characteristicBinaryWord s L l *
      characteristicBinaryWord s L m := by
  simp only [characteristicBinaryWord, List.map_append, List.prod_append]

private theorem move_across_bit (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) {i : ℕ} (hi : 0 < i) (hin : i < n)
    (b : Bool) :
    s.T i * ((if b then L else 1) * chain s.T 0 n) =
      ((if b then L else 1) * chain s.T 0 n) * s.T (i - 1) := by
  have h := s.move_inside_chain hi hin le_rfl
  cases b with
  | false => simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using h
  | true =>
    simp only [↓reduceIte]
    rw [← mul_assoc, (hL i hi hin).eq, mul_assoc, h, ← mul_assoc]

private theorem move_across_bits_right (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) {i : ℕ} (hin : i < n)
    (bits : List Bool) (hb : bits.length ≤ i) :
    s.T i * characteristicBinaryWord s L bits = characteristicBinaryWord s L bits * s.T (i - bits.length) := by
  induction bits generalizing i with
  | nil => simp
  | cons b bits ih =>
    rw [characteristicBinaryWord_cons, ← mul_assoc, move_across_bit s hL (by simp at hb; omega) hin,
      mul_assoc, ih (by omega) (by simp at hb; omega), ← mul_assoc,
      show i - 1 - bits.length = i - (b :: bits).length by simp; omega]

private theorem move_across_bits_left (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L) {i : ℕ}
    (bits : List Bool) (hb : i + bits.length < n) :
    characteristicBinaryWord s L bits * s.T i = s.T (i + bits.length) * characteristicBinaryWord s L bits := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
    have h := move_across_bit s hL (i := i + bits.length + 1) (by omega) (by simp at hb; omega) b
    rw [Nat.add_sub_cancel] at h
    rw [characteristicBinaryWord_cons, mul_assoc, ih (by simp at hb; omega), ← mul_assoc, ← h,
      mul_assoc, List.length_cons, Nat.add_assoc]

private theorem characteristicBinaryWord_swap_pair (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    {v u : A} (hv : ∀ i, i < n → v * s.T i = v) (hu : ∀ i, i < n → s.T i * u = u)
    (pre post : List Bool) (hn : pre.length + post.length + 2 ≤ n + 1) :
    v * characteristicBinaryWord s L (pre ++ true :: false :: post) * u =
      v * characteristicBinaryWord s L (pre ++ false :: true :: post) * u := by
  let S := chain s.T 0 n
  let Q := chain s.T 1 n * S
  let U := v * characteristicBinaryWord s L pre
  let V := characteristicBinaryWord s L post * u
  have hnpos : 0 < n := by omega
  have hs : S = s.T 0 * chain s.T 1 n := chain_step s.T hnpos
  have hc : Commute (chain s.T 1 n) L := by
    simpa [characteristicShift, chain] using
      commute_characteristicShift_word s hL 0 (a := 1) (d := n - 1) (by omega) (by omega) 0
  have hQ : s.T 0 * Q = Q * s.T (n - 1) := first_moves_across_double_cycle s hnpos
  have hfirst : (L * S) * S = (L * s.T 0) * Q := by
    simpa only [Q, mul_assoc] using congrArg (fun C : A => (L * C) * S) hs
  have hsecond : S * (L * S) = (s.T 0 * L) * Q := by
    have he := congrArg (fun C : A => C * (L * S)) hs
    calc
      _ = s.T 0 * ((chain s.T 1 n * L) * S) := by simpa only [mul_assoc] using he
      _ = _ := by rw [hc.eq]; simp only [Q, mul_assoc]
  have hdiff : (L * S) * S - S * (L * S) =
      (L * (s.T 0 - 1) - (s.T 0 - 1) * L) * Q := by
    rw [hfirst, hsecond]
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  have hleft : U * (s.T 0 - 1) = 0 := by
    dsimp only [U]
    rw [mul_sub, mul_one, mul_assoc, move_across_bits_left s hL pre (by omega),
      ← mul_assoc, hv _ (by omega), sub_self]
  have hpost : s.T (n - 1) * V = V := by
    dsimp only [V]
    rw [← mul_assoc, move_across_bits_right s hL (by omega) post (by omega),
      mul_assoc, hu _ (by omega)]
  have hright : (s.T 0 - 1) * (Q * V) = 0 := by
    rw [sub_mul, one_mul, ← mul_assoc, hQ, mul_assoc, hpost, sub_self]
  have he : U * (((L * S) * S - S * (L * S)) * V) = 0 := by
    rw [hdiff]
    calc
      _ = U * (L * ((s.T 0 - 1) * (Q * V))) - ((U * (s.T 0 - 1)) * L) * (Q * V) := by
        simp only [sub_mul, mul_sub, mul_assoc]
      _ = 0 := by simp only [hleft, hright, mul_zero, zero_mul, sub_self]
  apply sub_eq_zero.mp
  simpa only [characteristicBinaryWord_append, characteristicBinaryWord_cons, ↓reduceIte,
    Bool.false_eq_true, one_mul, U, V, S, sub_mul, mul_sub, mul_assoc] using he

private theorem characteristicBinaryWord_perm_context (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    {v u : A} (hv : ∀ i, i < n → v * s.T i = v) (hu : ∀ i, i < n → s.T i * u = u)
    {l m : List Bool} (h : l.Perm m) (pre : List Bool) (hn : pre.length + l.length ≤ n + 1) :
    v * characteristicBinaryWord s L (pre ++ l) * u =
      v * characteristicBinaryWord s L (pre ++ m) * u := by
  induction h generalizing pre with
  | nil => rfl
  | @cons b l m h ih =>
    have he := ih (pre ++ [b]) (by simpa only [List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hn)
    simpa only [List.append_assoc, List.singleton_append] using he
  | swap a b t =>
    have hbound : pre.length + t.length + 2 ≤ n + 1 := by
      simpa only [List.length_cons, Nat.add_assoc] using hn
    have he := characteristicBinaryWord_swap_pair s hL hv hu pre t hbound
    cases a <;> cases b <;> first | rfl | exact he | exact he.symm
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ pre hn).trans (ih₂ pre (by simpa only [← h₁.length_eq] using hn))

/-- On contracting the two ends with common sign eigenvectors, each binary
term of the expansion depends only on the number of occurrences of `L`. -/
theorem characteristicBinaryWord_compressed (s : System K A z n) {L : A}
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    {v u : A} (hv : ∀ i, i < n → v * s.T i = v) (hu : ∀ i, i < n → s.T i * u = u)
    (bits : List Bool) (hn : bits.length ≤ n + 1) :
    v * characteristicBinaryWord s L bits * u = v * (L * chain s.T 0 n) ^ bits.count true * u := by
  let sorted := List.replicate (bits.count true) true ++ List.replicate (bits.count false) false
  have hperm : bits.Perm sorted := by
    rw [List.perm_iff_count]
    intro x
    cases x <;> simp [sorted, List.count_replicate]
  have he := characteristicBinaryWord_perm_context s hL hv hu hperm [] (by simpa using hn)
  simp only [List.nil_append] at he
  have hS : chain s.T 0 n * u = u := word_mul_of_eigen _
    (fun i _ hi => hu i (by simpa using hi))
  have hSpow (k : ℕ) : chain s.T 0 n ^ k * u = u := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hS, ih]
  have hrep (k : ℕ) (b : Bool) :
      characteristicBinaryWord s L (List.replicate k b) = ((if b then L else 1) * chain s.T 0 n) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, characteristicBinaryWord_cons, ih, pow_succ']
  rw [he]
  dsimp only [sorted]
  rw [characteristicBinaryWord_append, hrep, hrep]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_assoc, hSpow]

end BinaryExpansion

section RankOne

open Hecke

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- When the top sign projector has rank one, the characteristic word
acts on its normalized alternating vector by its scalar contraction.
This is the rank-one step of (2.14) and (3.7). -/
theorem paperCharacteristicWord_rankOne (q : K)
    (s : System K (Module.End K V) (q ^ 2) n) {L : Module.End K V}
    (x : Subring.center (Module.End K V))
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L)
    (hre : s.T 0 * L * s.T 0 * L = L * s.T 0 * L * s.T 0)
    (hn : ∀ k < n + 1, geometric (q ^ 2) (k + 1) ≠ 0)
    {u : V} {v : V →ₗ[K] K} (hvu : v u = 1)
    (hP : ∀ y, antisymmetrizer s.T (q ^ 2) (n + 1) y = v y • u) :
    paperCharacteristicWord q s L x u = v (paperCharacteristicWord q s L x u) • u := by
  let P := antisymmetrizer s.T (q ^ 2) (n + 1)
  have hPu : P u = u := by
    exact (hP u).trans (by rw [hvu, one_smul])
  have he := paperCharacteristicWord_sign_projection q s x hL hre hn
    (u := P) (fun i hi => s.left_eigen le_rfl (by omega))
  have hv := DFunLike.congr_fun he u
  change P (paperCharacteristicWord q s L x (P u)) = paperCharacteristicWord q s L x (P u) at hv
  rw [hPu, hP] at hv
  exact hv.symm

end RankOne

end QuantumCharacteristicIdentities
