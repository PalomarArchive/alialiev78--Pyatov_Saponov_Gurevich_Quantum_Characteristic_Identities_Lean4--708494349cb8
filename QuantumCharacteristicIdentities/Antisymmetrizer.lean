module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import QuantumCharacteristicIdentities.Newton
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Hecke antisymmetrizers by a shuffle recursion. In the normalized
generators `Tᵢ = -q Rᵢ`, the antisymmetric eigenvalue is `1`. -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Hecke

open scoped BigOperators

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Operators in the normalization `Tᵢ = -q Rᵢ`, with `z = q²`. -/
structure System (K A : Type*) [Field K] [Ring A] [Algebra K A] (z : K) (size : ℕ) where
  T : ℕ → A
  quadratic : ∀ i, i < size → T i * T i = (1 - z) • T i + z • (1 : A)
  braid : ∀ i, i + 1 < size → T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1)
  distant : ∀ i j, i + 1 < j → j < size → Commute (T i) (T j)

variable {z : K} {size : ℕ}

/-- Ascending product of `length` consecutive generators, starting at `start`. -/
def word (t : ℕ → A) (start length : ℕ) : A :=
  Nat.rec (motive := fun _ => ℕ → A) (fun _ => 1)
    (fun _ tail a => t a * tail (a + 1)) length start

@[simp] theorem word_zero (t : ℕ → A) (a : ℕ) : word t a 0 = 1 := rfl

theorem word_succ (t : ℕ → A) (a k : ℕ) :
    word t a (k + 1) = t a * word t (a + 1) k := rfl

theorem word_succ_right (t : ℕ → A) (a k : ℕ) :
    word t a (k + 1) = word t a k * t (a + k) := by
  induction k generalizing a with
  | zero => simp [word]
  | succ k ih =>
    rw [word_succ, ih, word_succ, ← mul_assoc, Nat.succ_add, Nat.add_succ]
    rfl

/-- Product `Tₐ ⋯ T_{n-1}` used in the `n+1` strand shuffle. -/
def chain (t : ℕ → A) (a n : ℕ) : A := word t a (n - a)

theorem chain_step (t : ℕ → A) {a n : ℕ} (h : a < n) :
    chain t a n = t a * chain t (a + 1) n := by
  unfold chain
  rw [show n - a = (n - (a + 1)) + 1 by omega, word_succ]

@[simp] theorem chain_self (t : ℕ → A) (n : ℕ) : chain t n n = 1 := by
  simp [chain]

theorem chain_step_right (t : ℕ → A) {a n : ℕ} (h : a < n) :
    chain t a n = chain t a (n - 1) * t (n - 1) := by
  unfold chain
  rw [show n - a = (n - 1 - a) + 1 by omega, word_succ_right,
    show a + (n - 1 - a) = n - 1 by omega]

theorem System.distant_word (s : System K A z size) {j a : ℕ} (h : j + 1 < a) (k : ℕ)
    (hb : a + k ≤ size) :
    Commute (s.T j) (word s.T a k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [word_succ]
    exact (s.distant j a h (by omega)).mul_right (ih (by omega) (by omega))

theorem System.move_inside_word (s : System K A z size) {j a k : ℕ} (h₁ : a < j)
    (h₂ : j < a + k) (hb : a + k ≤ size) :
    s.T j * word s.T a k = word s.T a k * s.T (j - 1) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases h : j = a + 1
    · have h' : j - 1 = a := by omega
      subst j
      rw [h', word_succ]
      cases k with
      | zero => omega
      | succ k =>
        rw [word_succ]
        have hd := (s.distant_word (j := a) (a := a + 1 + 1) (by omega) k (by omega)).eq
        calc
          s.T (a + 1) * (s.T a * (s.T (a + 1) * word s.T (a + 1 + 1) k)) =
              (s.T (a + 1) * s.T a * s.T (a + 1)) * word s.T (a + 1 + 1) k := by
                simp only [mul_assoc]
          _ = (s.T a * s.T (a + 1) * s.T a) * word s.T (a + 1 + 1) k := by
                rw [s.braid a (by omega)]
          _ = (s.T a * (s.T (a + 1) * word s.T (a + 1 + 1) k)) * s.T a := by
                simp only [mul_assoc, hd]
    · rw [word_succ, ← mul_assoc, (s.distant a j (by omega) (by omega)).eq.symm,
        mul_assoc, ih (a := a + 1) (by omega) (by omega) (by omega), ← mul_assoc]

theorem System.move_inside_chain (s : System K A z size) {j a n : ℕ} (h₁ : a < j)
    (h₂ : j < n) (hb : n ≤ size) :
    s.T j * chain s.T a n = chain s.T a n * s.T (j - 1) :=
  s.move_inside_word h₁ (by omega) (by omega)

theorem System.mul_chain_first (s : System K A z size) {j n : ℕ} (h : j < n) (hb : n ≤ size) :
    s.T j * chain s.T j n = (1 - z) • chain s.T j n + z • chain s.T (j + 1) n := by
  rw [chain_step s.T h, ← mul_assoc, s.quadratic j (by omega), add_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul]

/-- The scalar `[n]_z = 1 + z + ⋯ + z^(n-1)` used to normalize the shuffle. -/
def geometric (z : K) (n : ℕ) : K := ∑ a ∈ Finset.range n, z ^ a

/-- Weighted sum of shuffles of the last strand. -/
def shuffle (t : ℕ → A) (z : K) (n : ℕ) : A :=
  ∑ a ∈ Finset.range (n + 1), (z ^ a) • chain t a n

private theorem sum_congr_on_pair {D : Type*} [AddCommMonoid D] (n a b : ℕ)
    (ha : a < n) (hb : b < n) (hab : a ≠ b) (f g : ℕ → D)
    (hpair : f a + f b = g a + g b)
    (hother : ∀ i, i < n → i ≠ a → i ≠ b → f i = g i) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, g i := by
  have ha' := Finset.mem_range.mpr ha
  have hb' := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_range.mpr hb⟩
  have he : ∑ i ∈ ((Finset.range n).erase a).erase b, f i =
      ∑ i ∈ ((Finset.range n).erase a).erase b, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    have hi'' := Finset.mem_erase.mp hi'.2
    exact hother i (Finset.mem_range.mp hi''.2) hi''.1 hi'.1
  rw [← Finset.sum_erase_add _ f ha', ← Finset.sum_erase_add _ g ha',
    ← Finset.sum_erase_add _ f hb', ← Finset.sum_erase_add _ g hb', add_assoc, add_assoc, he]
  rw [add_comm (f b) (f a), hpair, add_comm (g a) (g b)]

theorem System.shuffle_eigen (s : System K A z size) {n j : ℕ} (hj : j < n) (hb : n ≤ size)
    {x : A} (hx : ∀ i, i + 1 < n → s.T i * x = x) :
    s.T j * (shuffle s.T z n * x) = shuffle s.T z n * x := by
  unfold shuffle
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
  apply sum_congr_on_pair (n + 1) j (j + 1) (by omega) (by omega) (by omega)
  · rw [s.mul_chain_first hj hb, ← chain_step s.T hj]
    simp only [add_mul, smul_mul_assoc]
    simp only [pow_succ]
    module
  · intro i hi hne₁ hne₂
    by_cases hab : i < j
    · rw [s.move_inside_chain hab hj hb, mul_assoc, hx (j - 1) (by omega)]
    · have hd : Commute (s.T j) (chain s.T i n) :=
        s.distant_word (by omega) (n - i) (by omega)
      rw [hd.eq, mul_assoc, hx j (by omega)]

/-- The normalized recursive antisymmetrizer. Theorems involving its
normalization assume the relevant geometric integers are nonzero. -/
def antisymmetrizer (t : ℕ → A) (z : K) (n : ℕ) : A :=
  Nat.rec 1 (fun k previous => (geometric z (k + 1))⁻¹ • (shuffle t z k * previous)) n

@[simp] theorem antisymmetrizer_zero (t : ℕ → A) (z : K) :
    antisymmetrizer t z 0 = 1 := rfl

theorem antisymmetrizer_step (t : ℕ → A) (z : K) (n : ℕ) :
    antisymmetrizer t z (n + 1) =
      (geometric z (n + 1))⁻¹ • (shuffle t z n * antisymmetrizer t z n) := rfl

/-- Ordered products and the projector recursion commute with a change of algebra. -/
theorem word_map {B : Type*} [Ring B] [Algebra K B] (f : A →ₐ[K] B)
    (t : ℕ → A) (a n : ℕ) : f (word t a n) = word (fun i => f (t i)) a n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [word_succ, word_succ, map_mul, ih]

theorem antisymmetrizer_map {B : Type*} [Ring B] [Algebra K B] (f : A →ₐ[K] B)
    (t : ℕ → A) (z : K) (n : ℕ) :
    f (antisymmetrizer t z n) = antisymmetrizer (fun i => f (t i)) z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [antisymmetrizer_step, antisymmetrizer_step, map_smul, map_mul, ih]
    unfold shuffle chain
    simp only [map_sum, map_smul, word_map]

@[simp] theorem antisymmetrizer_one (t : ℕ → A) (z : K) :
    antisymmetrizer t z 1 = 1 := by
  simp [antisymmetrizer, geometric, shuffle]

/-- The recursive projector has left eigenvalue one in the `T` normalization. -/
theorem System.left_eigen (s : System K A z size) {n i : ℕ} (hsize : n ≤ size + 1)
    (hi : i + 1 < n) :
    s.T i * antisymmetrizer s.T z n = antisymmetrizer s.T z n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [antisymmetrizer_step, mul_smul_comm,
      s.shuffle_eigen (by omega) (by omega) (fun _ hi => ih (by omega) hi)]

theorem word_mul_of_eigen (t : ℕ → A) {a k : ℕ} {x : A}
    (h : ∀ i, a ≤ i → i < a + k → t i * x = x) : word t a k * x = x := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [word_succ, mul_assoc, ih (a := a + 1) (fun i ha hb => h i (by omega) (by omega)),
      h a le_rfl (by omega)]

/-- A normalized shuffle acts as the identity on every common left
eigenvector for its generators. -/
theorem antisymmetrizer_mul_of_eigen (t : ℕ → A) (z : K) {n : ℕ} {x : A}
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) (hx : ∀ i, i + 1 < n → t i * x = x) :
    antisymmetrizer t z n * x = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [antisymmetrizer_step, smul_mul_assoc, mul_assoc, ih (fun k hk => hn k (by omega))
      (fun i hi => hx i (by omega)), shuffle, Finset.sum_mul]
    simp only [smul_mul_assoc]
    have he : ∑ a ∈ Finset.range (n + 1), z ^ a • (chain t a n * x) =
        ∑ a ∈ Finset.range (n + 1), z ^ a • x := by
      apply Finset.sum_congr rfl
      intro a ha
      apply congrArg (fun y : A => (z ^ a) • y)
      exact word_mul_of_eigen t (fun i hai hin => hx i (by omega))
    rw [he, ← Finset.sum_smul, ← geometric, smul_smul, inv_mul_cancel₀ (hn n (by omega)), one_smul]

theorem mul_word_of_eigen (t : ℕ → A) {a k : ℕ} {x : A}
    (h : ∀ i, a ≤ i → i < a + k → x * t i = x) : x * word t a k = x := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [word_succ, ← mul_assoc, h a le_rfl (by omega),
      ih (a := a + 1) (fun i ha hb => h i (by omega) (by omega))]

theorem mul_antisymmetrizer_of_eigen (t : ℕ → A) (z : K) {n : ℕ} {x : A}
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) (hx : ∀ i, i + 1 < n → x * t i = x) :
    x * antisymmetrizer t z n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : x * shuffle t z n = geometric z (n + 1) • x := by
      unfold shuffle geometric
      rw [Finset.mul_sum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [mul_smul_comm, chain, mul_word_of_eigen t (a := a) (k := n - a)
        (fun i hai hin => hx i (by omega))]
    rw [antisymmetrizer_step, mul_smul_comm, ← mul_assoc, hs, smul_mul_assoc,
      smul_smul, inv_mul_cancel₀ (hn n (by omega)), one_smul,
      ih (fun k hk => hn k (by omega)) (fun i hi => hx i (by omega))]

/-- Reverse all products while retaining the same normalized relations. -/
def System.op (s : System K A z size) : System K Aᵐᵒᵖ z size where
  T i := MulOpposite.op (s.T i)
  quadratic i hi := by
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_add,
      MulOpposite.unop_smul, MulOpposite.unop_one] using s.quadratic i hi
  braid i hi := by
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using s.braid i hi
  distant i j hij hj := by
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_op] using (s.distant i j hij hj).eq.symm

/-- The shuffle projection agrees with the reversed-product projection. -/
theorem System.antisymmetrizer_eq_unop (s : System K A z size) {n : ℕ} (hsize : n ≤ size + 1)
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) :
    antisymmetrizer s.T z n = MulOpposite.unop (antisymmetrizer s.op.T z n) := by
  let x := MulOpposite.unop (antisymmetrizer s.op.T z n)
  let p := antisymmetrizer s.T z n
  have hx : ∀ i, i + 1 < n → x * s.T i = x := by
    intro i hi
    simpa [x, System.op] using congrArg MulOpposite.unop (s.op.left_eigen hsize hi)
  have hp : ∀ i, i + 1 < n → MulOpposite.op p * s.op.T i = MulOpposite.op p := by
    intro i hi
    apply MulOpposite.unop_injective
    exact s.left_eigen hsize hi
  have hxp := mul_antisymmetrizer_of_eigen s.T z hn hx
  have hpx := congrArg MulOpposite.unop (mul_antisymmetrizer_of_eigen s.op.T z hn hp)
  exact hpx.symm.trans hxp

/-- The right eigenrelation of (2.16), in the normalization `Tᵢ = -q Rᵢ`. -/
theorem System.right_eigen (s : System K A z size) {n i : ℕ} (hsize : n ≤ size + 1)
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) (hi : i + 1 < n) :
    antisymmetrizer s.T z n * s.T i = antisymmetrizer s.T z n := by
  rw [s.antisymmetrizer_eq_unop hsize hn]
  simpa [System.op] using congrArg MulOpposite.unop (s.op.left_eigen hsize hi)

theorem System.idempotent (s : System K A z size) {n : ℕ} (hsize : n ≤ size + 1)
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) :
    antisymmetrizer s.T z n * antisymmetrizer s.T z n = antisymmetrizer s.T z n :=
  antisymmetrizer_mul_of_eigen s.T z hn (fun _ hi => s.left_eigen hsize hi)

/-- Absorption by an antisymmetrizer supported on a consecutive block of
strands. These are the two identities in (2.17). -/
theorem System.absorb_block (s : System K A z size) {m a n : ℕ} (hsize : n ≤ size + 1)
    (hm : ∀ k < m, geometric z (k + 1) ≠ 0)
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) (hab : a + m ≤ n) :
    let b := antisymmetrizer (fun i => s.T (a + i)) z m
    let p := antisymmetrizer s.T z n
    b * p = p ∧ p * b = p := by
  exact ⟨antisymmetrizer_mul_of_eigen _ _ hm (fun i hi => s.left_eigen hsize (by omega)),
    mul_antisymmetrizer_of_eigen _ _ hm (fun i hi => s.right_eigen hsize hn (by omega))⟩

/-- Compression of the last generator, written before converting from `T`
back to the paper's braid operators `R`. -/
theorem System.compression (s : System K A z size) {n : ℕ} (hsize : n ≤ size)
    (hz : ∀ k < n + 1, geometric z (k + 1) ≠ 0) :
    let p := antisymmetrizer s.T z n
    geometric z (n + 1) • antisymmetrizer s.T z (n + 1) =
      z ^ n • p + geometric z n • (p * s.T (n - 1) * p) := by
  dsimp only
  let p := antisymmetrizer s.T z n
  let pNext := antisymmetrizer s.T z (n + 1)
  have hpId : p * p = p := s.idempotent (n := n) (by omega) (fun k hk => hz k (by omega))
  have habs : p * pNext = pNext :=
    antisymmetrizer_mul_of_eigen _ _ (fun k hk => hz k (by omega))
      (fun i hi => s.left_eigen (by omega) (by omega))
  have hstep : geometric z (n + 1) • pNext = shuffle s.T z n * p := by
    dsimp only [pNext, p]
    rw [antisymmetrizer_step, smul_smul, mul_inv_cancel₀ (hz n (by omega)), one_smul]
  have he : p * (shuffle s.T z n * p) =
      geometric z n • (p * s.T (n - 1) * p) + z ^ n • p := by
    rw [shuffle, Finset.sum_range_succ, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
      chain_self]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, hpId]
    congr 1
    rw [geometric, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hd : p * chain s.T a (n - 1) = p :=
      mul_word_of_eigen s.T
        (fun i hai hin => s.right_eigen (by omega) (fun k hk => hz k (by omega)) (by omega))
    rw [chain_step_right s.T ha', ← mul_assoc, ← mul_assoc, hd]
  calc
    geometric z (n + 1) • pNext = geometric z (n + 1) • (p * pNext) := by rw [habs]
    _ = p * (shuffle s.T z n * p) := by rw [← hstep, mul_smul_comm]
    _ = z ^ n • p + geometric z n • (p * s.T (n - 1) * p) := he.trans (add_comm _ _)

theorem word_congr {t₁ t₂ : ℕ → A} {a k : ℕ}
    (h : ∀ i, a ≤ i → i < a + k → t₁ i = t₂ i) : word t₁ a k = word t₂ a k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [word_succ, word_succ, h a le_rfl (by omega)]
    rw [ih (a := a + 1) (fun i ha hi => h i (by omega) (by omega))]

theorem antisymmetrizer_congr {t₁ t₂ : ℕ → A} (z : K) {n : ℕ}
    (h : ∀ i, i + 1 < n → t₁ i = t₂ i) :
    antisymmetrizer t₁ z n = antisymmetrizer t₂ z n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [antisymmetrizer_step, antisymmetrizer_step, ih (fun i hi => h i (by omega))]
    have hs : shuffle t₁ z n = shuffle t₂ z n := by
      apply Finset.sum_congr rfl
      intro a _
      have hc : chain t₁ a n = chain t₂ a n :=
        word_congr (fun i ha hi => h i (by omega))
      rw [hc]
    rw [hs]

theorem commute_word {t : ℕ → A} {x : A} {a k : ℕ}
    (h : ∀ i, a ≤ i → i < a + k → Commute x (t i)) : Commute x (word t a k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [word_succ]
    exact (h a le_rfl (by omega)).mul_right
      (ih (fun i ha hi => h i (by omega) (by omega)))

/-- Any element commuting with the available generators commutes with their
recursive antisymmetrizer. -/
theorem commute_antisymmetrizer {t : ℕ → A} {x : A} (z : K) {n : ℕ}
    (h : ∀ i, i + 1 < n → Commute x (t i)) : Commute x (antisymmetrizer t z n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [antisymmetrizer_step]
    apply Commute.smul_right
    apply Commute.mul_right _ (ih (fun i hi => h i (by omega)))
    apply Commute.sum_right
    intro a _
    apply Commute.smul_right
    exact commute_word (fun i hai hin => h i (by omega))

/-- Restrict to the generators after the first `start` positions. -/
def System.shift (s : System K A z size) (start : ℕ) : System K A z (size - start) where
  T i := s.T (start + i)
  quadratic i hi := s.quadratic (start + i) (by omega)
  braid i hi := by simpa only [Nat.add_assoc] using s.braid (start + i) (by omega)
  distant i j hij hj := s.distant _ _ (by omega) (by omega)

/-- Reverse the finite sequence of available braid generators. -/
def System.reverse (s : System K A z size) : System K A z size where
  T i := s.T (size - 1 - i)
  quadratic i hi := s.quadratic _ (by omega)
  braid i hi := by
    rw [show size - 1 - i = (size - 1 - (i + 1)) + 1 by omega]
    exact (s.braid _ (by omega)).symm
  distant i j hij hj := (s.distant _ _ (by omega) (by omega)).symm

/-- Reversing the finite generator indexing preserves the top projector. -/
theorem System.antisymmetrizer_reverse (s : System K A z size)
    (hn : ∀ k < size + 1, geometric z (k + 1) ≠ 0) :
    antisymmetrizer s.reverse.T z (size + 1) = antisymmetrizer s.T z (size + 1) := by
  let p := antisymmetrizer s.T z (size + 1)
  let r := antisymmetrizer s.reverse.T z (size + 1)
  have hr : ∀ i, i + 1 < size + 1 → s.T i * r = r := by
    intro i hi
    simpa [r, System.reverse, show size - 1 - (size - 1 - i) = i by omega]
      using s.reverse.left_eigen (n := size + 1) (i := size - 1 - i) le_rfl (by omega)
  have hp : ∀ i, i + 1 < size + 1 → p * s.reverse.T i = p := by
    intro i hi
    exact s.right_eigen le_rfl hn (show (size - 1 - i) + 1 < size + 1 by omega)
  exact (antisymmetrizer_mul_of_eigen s.T z hn hr).symm.trans
    (mul_antisymmetrizer_of_eigen s.reverse.T z hn hp)

/-- Compression of the first generator against the block on the right,
before converting back to the `R` normalization of (2.19). -/
theorem System.compression_first (s : System K A z size) (hsize : 0 < size)
    (hz : ∀ k < size + 1, geometric z (k + 1) ≠ 0) :
    let p := antisymmetrizer (s.shift 1).T z size
    geometric z (size + 1) • antisymmetrizer s.T z (size + 1) =
      z ^ size • p + geometric z size • (p * s.T 0 * p) := by
  dsimp only
  have htop : (size - 1) + 1 = size := by omega
  have ht : antisymmetrizer s.reverse.T z size =
      antisymmetrizer (s.shift 1).reverse.T z size := by
    apply antisymmetrizer_congr
    intro i hi
    change s.T (size - 1 - i) = s.T (1 + ((size - 1) - 1 - i))
    congr 1
    omega
  have hshift := (s.shift 1).antisymmetrizer_reverse (fun k hk => hz k (by omega))
  rw [htop] at hshift
  have he := s.reverse.compression (n := size) le_rfl hz
  dsimp only at he
  rw [s.antisymmetrizer_reverse hz, ht, hshift] at he
  change _ = _ + _ • (_ * s.T (size - 1 - (size - 1)) * _) at he
  simpa only [Nat.sub_self] using he

/-- Translate the paper's unnormalized Hecke operators to eigenvalue-one
generators. The ring `A` may be a matrix ring or an endomorphism ring. -/
def System.ofBraid (q : K) (hq : q ≠ 0) (R : ℕ → A)
    (hquad : ∀ i, i < size → R i * R i = 1 + (q - q⁻¹) • R i)
    (hbraid : ∀ i, i + 1 < size → R i * R (i + 1) * R i = R (i + 1) * R i * R (i + 1))
    (hdistant : ∀ i j, i + 1 < j → j < size → Commute (R i) (R j)) : System K A (q ^ 2) size where
  T i := (-q) • R i
  quadratic i hi := by
    simp only [smul_mul_smul_comm, hquad i hi, smul_add, smul_smul]
    have h : (-q) * (-q) * (q - q⁻¹) = (1 - q ^ 2) * (-q) := by
      field_simp
      ring
    rw [h, show -q * -q = q ^ 2 by ring, add_comm]
  braid i hi := by
    simp only [smul_mul_smul_comm, hbraid i hi]
  distant i j hij hj := by
    show (-q) • R i * ((-q) • R j) = (-q) • R j * ((-q) • R i)
    simp only [smul_mul_smul_comm, (hdistant i j hij hj).eq]

theorem word_scaled (R : ℕ → A) (r : K) (a k : ℕ) :
    word (fun i => r • R i) a k = r ^ k • word R a k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [word_succ, word_succ, ih, smul_mul_smul_comm, pow_succ']

/-- The ascending shuffle in the original generators, before dividing by
the symmetric quantum integer `[n+1]_q`. -/
def paperShuffle (R : ℕ → A) (q : K) (n : ℕ) : A :=
  ∑ a ∈ Finset.range (n + 1), ((-1 : K) ^ (n - a) * q ^ a) • chain R a n

theorem shuffle_scaled (R : ℕ → A) (q : K) (n : ℕ) :
    shuffle (fun i => (-q) • R i) (q ^ 2) n = q ^ n • paperShuffle R q n := by
  unfold shuffle paperShuffle
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp only [chain, word_scaled, smul_smul]
  congr 1
  have hneg : (-q) ^ (n - a) = (-1 : K) ^ (n - a) * q ^ (n - a) := by
    rw [← mul_pow, neg_one_mul]
  have hsum : q ^ a * q ^ (n - a) = q ^ n := by
    rw [← pow_add, Nat.add_sub_of_le ha']
  rw [hneg, sq, mul_pow]
  calc
    q ^ a * q ^ a * ((-1 : K) ^ (n - a) * q ^ (n - a)) =
        (q ^ a * q ^ (n - a)) * ((-1 : K) ^ (n - a) * q ^ a) := by ring
    _ = _ := by rw [hsum]

/-- The recursive projection expressed in the scalar normalization of the
paper, with `P₁ = 1` and the ascending shuffle for each following `P`. -/
def paperProjector (R : ℕ → A) (q : K) (n : ℕ) : A :=
  antisymmetrizer (fun i => (-q) • R i) (q ^ 2) n

@[simp] theorem paperProjector_one (R : ℕ → A) (q : K) : paperProjector R q 1 = 1 :=
  antisymmetrizer_one _ _

theorem paperProjector_step (R : ℕ → A) (q : K) (hq : q ≠ 0) (n : ℕ) :
    paperProjector R q (n + 1) = (qInteger q (n + 1))⁻¹ • (paperShuffle R q n *
      paperProjector R q n) := by
  unfold paperProjector
  rw [antisymmetrizer_step, shuffle_scaled, smul_mul_assoc, smul_smul]
  have hg : geometric (q ^ 2) (n + 1) = qInteger q (n + 1) * q ^ n :=
    (qInteger_succ_mul_pow q hq n).symm
  rw [hg, mul_inv_rev, mul_comm ((q ^ n)⁻¹), mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hq), mul_one]

/-- The unnormalized braid operator associated to the normalized Hecke
generator in a system with `z = q²`. -/
def System.originalGenerator (q : K) (s : System K A (q ^ 2) size) (i : ℕ) : A :=
  (-q)⁻¹ • s.T i

theorem System.smul_originalGenerator (q : K) (s : System K A (q ^ 2) size)
    (hq : q ≠ 0) (i : ℕ) : (-q) • s.originalGenerator q i = s.T i := by
  rw [originalGenerator, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hq), one_smul]

theorem System.ofBraid_originalGenerator (q : K) (hq : q ≠ 0) (R : ℕ → A)
    (hquad : ∀ i, i < size → R i * R i = 1 + (q - q⁻¹) • R i)
    (hbraid : ∀ i, i + 1 < size → R i * R (i + 1) * R i = R (i + 1) * R i * R (i + 1))
    (hdistant : ∀ i j, i + 1 < j → j < size → Commute (R i) (R j)) (i : ℕ) :
    (System.ofBraid q hq R hquad hbraid hdistant).originalGenerator q i = R i := by
  rw [originalGenerator]
  change (-q)⁻¹ • ((-q) • R i) = R i
  rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul]

/-- The left and right eigenrelations (2.16) with eigenvalue `-q⁻¹`. -/
theorem System.paper_eigen (q : K) (s : System K A (q ^ 2) size) {n i : ℕ}
    (hsize : n ≤ size + 1) (hi : i + 1 < n)
    (hn : ∀ k < n, geometric (q ^ 2) (k + 1) ≠ 0) :
    let p := antisymmetrizer s.T (q ^ 2) n
    s.originalGenerator q i * p = (-q⁻¹) • p ∧ p * s.originalGenerator q i = (-q⁻¹) • p := by
  dsimp only
  rw [originalGenerator, inv_neg, smul_mul_assoc, mul_smul_comm,
    s.left_eigen hsize hi, s.right_eigen hsize hn hi]
  exact ⟨rfl, rfl⟩

private theorem compression_to_paper (q : K) (hq : q ≠ 0) (k : ℕ)
    (hqi : qInteger q (k + 1) ≠ 0) (p pNext x : A)
    (h : geometric (q ^ 2) (k + 2) • pNext = (q ^ 2) ^ (k + 1) • p +
      geometric (q ^ 2) (k + 1) • ((-q) • x)) :
    x = -(qInteger q (k + 2) / qInteger q (k + 1)) • pNext +
      (q ^ (k + 1) / qInteger q (k + 1)) • p := by
  have hgNext : geometric (q ^ 2) (k + 2) = qInteger q (k + 2) * q ^ (k + 1) :=
    (qInteger_succ_mul_pow q hq (k + 1)).symm
  have hg : geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k :=
    (qInteger_succ_mul_pow q hq k).symm
  have hx : qInteger q (k + 1) * q ^ k * (-q) = -(q ^ (k + 1) * qInteger q (k + 1)) := by
    rw [pow_succ]
    ring
  rw [hgNext, hg, sq, mul_pow, smul_smul, hx] at h
  have hf : q ^ (k + 1) • (qInteger q (k + 2) • pNext) =
      q ^ (k + 1) • (q ^ (k + 1) • p - qInteger q (k + 1) • x) := by
    rw [smul_smul, smul_sub, smul_smul, smul_smul,
      mul_comm (q ^ (k + 1)) (qInteger q (k + 2)), sub_eq_add_neg, ← neg_smul]
    exact h
  have hf' := congrArg (fun y : A => (q ^ (k + 1))⁻¹ • y) hf
  simp only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul, one_smul] at hf'
  have hx' : qInteger q (k + 1) • x = q ^ (k + 1) • p - qInteger q (k + 2) • pNext := by
    rw [hf']
    abel
  calc
    x = (qInteger q (k + 1))⁻¹ • (qInteger q (k + 1) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hqi, one_smul]
    _ = _ := by
      rw [hx', smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul, add_comm]
      simp only [div_eq_mul_inv, mul_comm ((qInteger q (k + 1))⁻¹)]

/-- The exact compression formula (2.18), with `n = k+1` strands in
the smaller projector and zero-based generator indices. -/
theorem System.paper_compression (q : K) (s : System K A (q ^ 2) size) (hq : q ≠ 0) {k : ℕ}
    (hsize : k + 1 ≤ size) (hqi : qInteger q (k + 1) ≠ 0)
    (hz : ∀ j < k + 2, geometric (q ^ 2) (j + 1) ≠ 0) :
    let p := antisymmetrizer s.T (q ^ 2) (k + 1)
    p * s.originalGenerator q k * p =
      -(qInteger q (k + 2) / qInteger q (k + 1)) • antisymmetrizer s.T (q ^ 2) (k + 2) +
      (q ^ (k + 1) / qInteger q (k + 1)) • p := by
  dsimp only
  have he := s.compression hsize hz
  dsimp only at he
  rw [Nat.add_sub_cancel, ← s.smul_originalGenerator q hq k,
    mul_smul_comm, smul_mul_assoc] at he
  exact compression_to_paper q hq k hqi _ _ _ he

/-- The exact compression formula (2.19), for the shifted projector on
the right. -/
theorem System.paper_compression_first (q : K) {k : ℕ} (s : System K A (q ^ 2) (k + 1))
    (hq : q ≠ 0) (hqi : qInteger q (k + 1) ≠ 0)
    (hz : ∀ j < k + 2, geometric (q ^ 2) (j + 1) ≠ 0) :
    let p := antisymmetrizer (s.shift 1).T (q ^ 2) (k + 1)
    p * s.originalGenerator q 0 * p =
      -(qInteger q (k + 2) / qInteger q (k + 1)) • antisymmetrizer s.T (q ^ 2) (k + 2) +
      (q ^ (k + 1) / qInteger q (k + 1)) • p := by
  dsimp only
  have he := s.compression_first (by omega) hz
  dsimp only at he
  rw [← s.smul_originalGenerator q hq 0, mul_smul_comm, smul_mul_assoc] at he
  exact compression_to_paper q hq k hqi _ _ _ he

section RankOne

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The tensor decomposition (2.21) of a rank-one idempotent. -/
theorem rankOne_projector (P : Module.End K V) (hp : P * P = P)
    (hrank : Module.finrank K (LinearMap.range P) = 1) :
    ∃ u : V, ∃ v : V →ₗ[K] K, v u = 1 ∧ ∀ x, P x = v x • u := by
  let e : LinearMap.range P ≃ₗ[K] K :=
    (Module.nonempty_linearEquiv_of_finrank_eq_one hrank).some.symm
  let u' := e.symm 1
  let v := e.toLinearMap.comp P.rangeRestrict
  refine ⟨u'.1, v, ?_, ?_⟩
  · have hu' : P.rangeRestrict u'.1 = u' := by
      apply Subtype.ext
      obtain ⟨x, hx⟩ := u'.2
      change P u'.1 = u'.1
      rw [← hx]
      exact DFunLike.congr_fun hp x
    change e (P.rangeRestrict u'.1) = 1
    rw [hu']
    exact e.apply_symm_apply 1
  · intro x
    have hv : P.rangeRestrict x = v x • u' := by
      apply e.injective
      rw [map_smul]
      change v x = v x • e (e.symm 1)
      rw [e.apply_symm_apply, smul_eq_mul, mul_one]
    exact congrArg Subtype.val hv

/-- The vector and covector in the rank-one factorization of an
antisymmetrizer satisfy the left and right eigen equations (2.22). -/
theorem System.leviCivita (s : System K (Module.End K V) z size) {n : ℕ} (hsize : n ≤ size + 1)
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0)
    (hrank : Module.finrank K (LinearMap.range (antisymmetrizer s.T z n)) = 1) :
    ∃ u : V, ∃ v : V →ₗ[K] K, v u = 1 ∧
      (∀ x, antisymmetrizer s.T z n x = v x • u) ∧
      (∀ i, i + 1 < n → s.T i u = u) ∧
      (∀ i, i + 1 < n → ∀ x, v (s.T i x) = v x) := by
  obtain ⟨u, v, hvu, hP⟩ := rankOne_projector _ (s.idempotent hsize hn) hrank
  have hPu : antisymmetrizer s.T z n u = u := by rw [hP, hvu, one_smul]
  refine ⟨u, v, hvu, hP, ?_, ?_⟩
  · intro i hi
    have h := DFunLike.congr_fun (s.left_eigen hsize hi) u
    change s.T i (antisymmetrizer s.T z n u) = antisymmetrizer s.T z n u at h
    simpa only [hPu] using h
  · intro i hi x
    have h := DFunLike.congr_fun (s.right_eigen hsize hn hi) x
    change antisymmetrizer s.T z n (s.T i x) = antisymmetrizer s.T z n x at h
    rw [hP, hP] at h
    have hv := congrArg v h
    simpa only [map_smul, hvu, smul_eq_mul, mul_one] using hv

end RankOne

end QuantumCharacteristicIdentities.Hecke
