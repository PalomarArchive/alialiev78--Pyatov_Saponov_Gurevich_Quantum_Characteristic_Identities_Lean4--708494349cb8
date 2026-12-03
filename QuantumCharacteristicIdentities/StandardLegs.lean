module

public import QuantumCharacteristicIdentities.Antisymmetrizer
public import QuantumCharacteristicIdentities.StandardR
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Adjacent placements of the standard braid on an arbitrary tensor power. -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix StandardBraid

variable {K ι : Type*} [Field K]

/-- Interchange two tensor positions in a basis word. -/
def swapTensor {n : ℕ} (i j : Fin n) (word : Fin n → ι) : Fin n → ι :=
  word ∘ Equiv.swap i j

@[simp] theorem swapTensor_left {n : ℕ} (i j : Fin n) (w : Fin n → ι) :
    swapTensor i j w i = w j := by simp [swapTensor]

@[simp] theorem swapTensor_right {n : ℕ} (i j : Fin n) (w : Fin n → ι) :
    swapTensor i j w j = w i := by simp [swapTensor]

theorem swapTensor_other {n : ℕ} {i j k : Fin n} (hi : k ≠ i) (hj : k ≠ j)
    (w : Fin n → ι) : swapTensor i j w k = w k := by
  simp [swapTensor, Equiv.swap_apply_of_ne_of_ne hi hj]

@[simp] theorem swapTensor_twice {n : ℕ} (i j : Fin n) (w : Fin n → ι) :
    swapTensor i j (swapTensor i j w) = w := by
  funext k
  simp [swapTensor]

theorem swapTensor_eq_self {n : ℕ} {i j : Fin n} {w : Fin n → ι} (h : w i = w j) :
    swapTensor i j w = w := by
  funext t
  by_cases hi : t = i
  · subst t
    simp [h]
  · by_cases hj : t = j
    · subst t
      simp [h]
    · exact swapTensor_other hi hj w

theorem swapTensor_commute {n : ℕ} {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (w : Fin n → ι) :
    swapTensor i j (swapTensor k l w) = swapTensor k l (swapTensor i j w) := by
  funext t
  by_cases hi : t = i
  · subst t
    rw [swapTensor_left, swapTensor_other hik hil, swapTensor_left, swapTensor_other hjk hjl]
  · by_cases hj : t = j
    · subst t
      rw [swapTensor_right, swapTensor_other hjk hjl, swapTensor_right, swapTensor_other hik hil]
    · by_cases hk : t = k
      · subst t
        rw [swapTensor_other hik.symm hjk.symm, swapTensor_left, swapTensor_left,
          swapTensor_other hil.symm hjl.symm]
      · by_cases hl : t = l
        · subst t
          rw [swapTensor_other hil.symm hjl.symm, swapTensor_right, swapTensor_right,
            swapTensor_other hik.symm hjk.symm]
        · rw [swapTensor_other hi hj, swapTensor_other hk hl, swapTensor_other hk hl,
            swapTensor_other hi hj]

variable [LinearOrder ι]

/-- The standard braid acting on two positions of the tensor power. -/
def standardLeg {n : ℕ} (q : K) (i j : Fin n) : Module.End K ((Fin n → ι) → K) where
  toFun f := fun w => swapWeight q (w i) (w j) * f (swapTensor i j w) +
    diagWeight q (w i) (w j) * f w
  map_add' f g := by
    funext w
    simp only [Pi.add_apply]
    ring
  map_smul' r f := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

@[simp] theorem standardLeg_apply {n : ℕ} (q : K) (i j : Fin n)
    (f : (Fin n → ι) → K) (w : Fin n → ι) :
    standardLeg q i j f w = swapWeight q (w i) (w j) * f (swapTensor i j w) +
      diagWeight q (w i) (w j) * f w := rfl

/-- Hecke's quadratic relation at any tensor placement. -/
theorem standardLeg_hecke {n : ℕ} (q : K) (i j : Fin n) (hq : q ≠ 0) :
    let r : Module.End K ((Fin n → ι) → K) := standardLeg q i j
    r * r = 1 + (q - q⁻¹) • r := by
  ext f w
  change standardLeg q i j (standardLeg q i j f) w = f w + (q - q⁻¹) * standardLeg q i j f w
  simp only [standardLeg_apply, swapTensor_left, swapTensor_right, swapTensor_twice]
  rcases lt_trichotomy (w i) (w j) with h | h | h
  · simp [swapWeight, diagWeight, ne_of_lt h, Ne.symm (ne_of_lt h), h, not_lt_of_gt h]
  · rw [swapTensor_eq_self h]
    simp [swapWeight, diagWeight, h]
    field_simp
    ring
  · simp [swapWeight, diagWeight, ne_of_lt h, Ne.symm (ne_of_lt h), h, not_lt_of_gt h]

/-- Braid operators on disjoint positions commute. -/
theorem standardLeg_commute {n : ℕ} (q : K) {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (standardLeg (ι := ι) q i j) (standardLeg q k l) := by
  show standardLeg (ι := ι) q i j * standardLeg q k l = standardLeg q k l * standardLeg q i j
  ext f w
  change standardLeg q i j (standardLeg q k l f) w = standardLeg q k l (standardLeg q i j f) w
  simp only [standardLeg_apply, swapTensor_other hik hil, swapTensor_other hjk hjl,
    swapTensor_other hik.symm hjk.symm, swapTensor_other hil.symm hjl.symm,
    swapTensor_commute hik hil hjk hjl]
  ring

private def patchTriple {n : ℕ} (i j k : Fin n) (w : Fin n → ι) (a : ι × ι × ι) : Fin n → ι :=
  fun h => if h = i then a.1 else if h = j then a.2.1 else if h = k then a.2.2 else w h

omit [LinearOrder ι] in
private theorem patchTriple_swap_first {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (w : Fin n → ι) (a b c : ι) :
    swapTensor i j (patchTriple i j k w (a, b, c)) = patchTriple i j k w (b, a, c) := by
  funext h
  by_cases hi : h = i
  · subst h
    simp [patchTriple, hij.symm]
  · by_cases hj : h = j
    · subst h
      simp [patchTriple, hi]
    · rw [swapTensor_other hi hj]
      simp [patchTriple, hi, hj]

omit [LinearOrder ι] in
private theorem patchTriple_swap_last {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Fin n → ι) (a b c : ι) :
    swapTensor j k (patchTriple i j k w (a, b, c)) = patchTriple i j k w (a, c, b) := by
  funext h
  by_cases hj : h = j
  · subst h
    simp [patchTriple, hij.symm, hik.symm, hjk.symm]
  · by_cases hk : h = k
    · subst h
      simp [patchTriple, hij.symm, hik.symm, hj]
    · rw [swapTensor_other hj hk]
      simp [patchTriple, hj, hk]

omit [LinearOrder ι] in
private theorem patchTriple_self {n : ℕ} (i j k : Fin n) (w : Fin n → ι) :
    patchTriple i j k w (w i, w j, w k) = w := by
  funext h
  unfold patchTriple
  split <;> try simp_all
  split <;> try simp_all

private def restrictTriple {n : ℕ} (i j k : Fin n) (w : Fin n → ι)
    (f : (Fin n → ι) → K) : ι × ι × ι → K := fun a => f (patchTriple i j k w a)

private theorem sparse_mulVec_left {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → α) (d b : α → K) (hi : Function.Involutive s) (hs : ∀ x, d (s x) = d x)
    (f : α → K) (a : α) :
    (sparseMatrix s d b *ᵥ f) a = d a * f (s a) + b a * f a := by
  have he (j : α) : a = s j ↔ s a = j := by
    constructor
    · intro h
      exact (congrArg s h).trans (hi j)
    · intro h
      exact (hi a).symm.trans (congrArg s h)
  simp [Matrix.mulVec, dotProduct, sparseMatrix, add_mul, ite_mul, Finset.sum_add_distrib, he, hs]

private theorem restrictTriple_leg_first [Fintype ι] {n : ℕ} (q : K) {i j k : Fin n}
    (hij : i ≠ j) (w : Fin n → ι) (f : (Fin n → ι) → K) :
    restrictTriple i j k w (standardLeg q i j f) = standardR12 q *ᵥ restrictTriple i j k w f := by
  funext ⟨a, b, c⟩
  have he := sparse_mulVec_left (fun x : ι × ι × ι => (x.2.1, x.1, x.2.2))
    (fun x => swapWeight q x.1 x.2.1) (fun x => diagWeight q x.1 x.2.1)
    (fun _ => rfl) (fun x => by simp [swapWeight, eq_comm]) (restrictTriple i j k w f) (a, b, c)
  change standardLeg q i j f (patchTriple i j k w (a, b, c)) = _
  rw [standardLeg_apply, patchTriple_swap_first hij]
  simpa [restrictTriple, standardR12, patchTriple, hij.symm] using he.symm

private theorem restrictTriple_leg_last [Fintype ι] {n : ℕ} (q : K) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (w : Fin n → ι) (f : (Fin n → ι) → K) :
    restrictTriple i j k w (standardLeg q j k f) = standardR23 q *ᵥ restrictTriple i j k w f := by
  funext ⟨a, b, c⟩
  have he := sparse_mulVec_left (fun x : ι × ι × ι => (x.1, x.2.2, x.2.1))
    (fun x => swapWeight q x.2.1 x.2.2) (fun x => diagWeight q x.2.1 x.2.2)
    (fun _ => rfl) (fun x => by simp [swapWeight, eq_comm]) (restrictTriple i j k w f) (a, b, c)
  change standardLeg q j k f (patchTriple i j k w (a, b, c)) = _
  rw [standardLeg_apply, patchTriple_swap_last hij hik hjk]
  simpa [restrictTriple, standardR23, patchTriple, hij.symm, hik.symm, hjk.symm] using he.symm

/-- The three-leg braid equation is transported to any three distinct
positions by restricting a function to that triple of basis labels. -/
theorem standardLeg_braid [Fintype ι] {n : ℕ} (q : K) (hq : q ≠ 0) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    standardLeg (ι := ι) q i j * standardLeg q j k * standardLeg q i j =
      standardLeg q j k * standardLeg q i j * standardLeg q j k := by
  apply LinearMap.ext
  intro f
  funext w
  change standardLeg q i j (standardLeg q j k (standardLeg q i j f)) w =
    standardLeg q j k (standardLeg q i j (standardLeg q j k f)) w
  have h := congrArg (fun a : Matrix (ι × ι × ι) (ι × ι × ι) K =>
    a *ᵥ restrictTriple i j k w f) (standardR_yang_baxter (ι := ι) q hq)
  simp only [← Matrix.mulVec_mulVec, ← restrictTriple_leg_first q hij,
    ← restrictTriple_leg_last q hij hik hjk] at h
  simpa only [restrictTriple, patchTriple_self] using congrFun h (w i, w j, w k)

/-- On an `n`-fold tensor power, generator `i` acts on positions `i,i+1`
when both positions exist. -/
def standardAdjacent (q : K) (n i : ℕ) : Module.End K ((Fin n → ι) → K) :=
  if h : i + 1 < n then standardLeg q ⟨i, Nat.lt_trans (Nat.lt_succ_self i) h⟩ ⟨i + 1, h⟩ else 1

/-- The operators on an arbitrary tensor power form the bounded Hecke
system used by the recursive antisymmetrizer. -/
def standardSystem [Fintype ι] (q : K) (hq : q ≠ 0) (n : ℕ) :
    Hecke.System K (Module.End K ((Fin n → ι) → K)) (q ^ 2) (n - 1) :=
  Hecke.System.ofBraid q hq (standardAdjacent q n)
    (fun i hi => by
      have hb : i + 1 < n := by omega
      simpa [standardAdjacent, hb] using
        standardLeg_hecke (ι := ι) q (⟨i, by omega⟩ : Fin n) ⟨i + 1, hb⟩ hq)
    (fun i hi => by
      have h0 : i < n := by omega
      have h1 : i + 1 < n := by omega
      have h2 : (i + 1) + 1 < n := by omega
      let a : Fin n := ⟨i, h0⟩
      let b : Fin n := ⟨i + 1, h1⟩
      let c : Fin n := ⟨(i + 1) + 1, h2⟩
      have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
      have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
      have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [b, c] at hv; omega
      simpa [standardAdjacent, h1, h2, a, b, c] using
        standardLeg_braid (ι := ι) q hq hab hac hbc)
    (fun i j hij hj => by
      have hi' : i + 1 < n := by omega
      have hj' : j + 1 < n := by omega
      let a : Fin n := ⟨i, by omega⟩
      let b : Fin n := ⟨i + 1, hi'⟩
      let c : Fin n := ⟨j, by omega⟩
      let d : Fin n := ⟨j + 1, hj'⟩
      have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
      have had : a ≠ d := by intro h; have hv := congrArg Fin.val h; dsimp [a, d] at hv; omega
      have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [b, c] at hv; omega
      have hbd : b ≠ d := by intro h; have hv := congrArg Fin.val h; dsimp [b, d] at hv; omega
      simpa [standardAdjacent, hi', hj', a, b, c, d] using
        standardLeg_commute (ι := ι) q hac had hbc hbd)

end QuantumCharacteristicIdentities
