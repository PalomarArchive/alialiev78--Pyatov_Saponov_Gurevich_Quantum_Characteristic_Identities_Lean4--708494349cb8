module

public import QuantumCharacteristicIdentities.StandardCharacteristic
public import QuantumCharacteristicIdentities.StandardCenterCorners
import QuantumCharacteristicIdentities.AdjointInvariant
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # Diagonal conjugation and the first diagonal generator

Diagonal conjugation gives automorphisms of the standard reflection
equation algebra. Its first diagonal generator intertwines a particular
one-coordinate conjugation with the identity. A central element is
therefore fixed by that conjugation whenever the generator is regular.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardCenterTorus

open Matrix StandardBraid StandardCorner

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I] [LinearOrder I]

/-- A diagonal matrix of scalars from the coefficient field. -/
def scalarDiagonal {J : Type*} [DecidableEq J] (u : J → Kˣ) : Matrix J J A :=
  diagonal fun j => algebraMap K A (u j)

/-- Conjugation by a diagonal matrix of units. -/
def conjugate {J : Type*} [DecidableEq J] [Fintype J] (u : J → Kˣ) (L : Matrix J J A) :
    Matrix J J A :=
  scalarDiagonal u * L * scalarDiagonal (fun i => (u i)⁻¹)

omit [Fintype I] [LinearOrder I] in
private theorem inverse_mul_diagonal {J : Type*} [DecidableEq J] [Fintype J]
    (u : J → Kˣ) : (scalarDiagonal (fun i => (u i)⁻¹) : Matrix J J A) * scalarDiagonal u = 1 := by
  rw [scalarDiagonal, scalarDiagonal, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [← map_mul]
  · simp [diagonal, hij]

omit [Fintype I] [LinearOrder I] in
theorem conjugate_apply {J : Type*} [DecidableEq J] [Fintype J]
    (u : J → Kˣ) (L : Matrix J J A) (i j : J) :
    conjugate u L i j = ((u i : K) * (↑((u j)⁻¹) : K)) • L i j := by
  rw [conjugate, scalarDiagonal, scalarDiagonal, mul_diagonal, diagonal_mul, Algebra.smul_def,
    map_mul, mul_assoc, ← Algebra.commutes _ (L i j), mul_assoc]

omit [Fintype I] [LinearOrder I] in
theorem conjugate_mul {J : Type*} [DecidableEq J] [Fintype J]
    (u : J → Kˣ) (L M : Matrix J J A) :
    conjugate u (L * M) = conjugate u L * conjugate u M := by
  unfold conjugate
  calc
    _ = (scalarDiagonal u * L) * (1 * (M * scalarDiagonal (fun i => (u i)⁻¹))) := by
      simp only [one_mul, mul_assoc]
    _ = _ := by rw [← inverse_mul_diagonal u]; simp only [mul_assoc]

omit [Fintype I] [LinearOrder I] in
theorem conjugate_one {J : Type*} [DecidableEq J] [Fintype J] (u : J → Kˣ) :
    conjugate u (1 : Matrix J J A) = 1 := by
  rw [conjugate, mul_one]
  simpa only [inv_inv] using inverse_mul_diagonal (fun i => (u i)⁻¹)

omit [Fintype I] [LinearOrder I] in
theorem conjugate_pow {J : Type*} [DecidableEq J] [Fintype J]
    (u : J → Kˣ) (L : Matrix J J A) (n : ℕ) :
    conjugate u (L ^ n) = conjugate u L ^ n := by
  induction n with
  | zero => simp only [pow_zero, conjugate_one]
  | succ n ih => rw [pow_succ, conjugate_mul, ih, pow_succ]

/-- The product weights on the two tensor factors. -/
def tensorWeights (u : I → Kˣ) (i : I × I) : Kˣ := u i.1 * u i.2

private theorem conjugate_braid (u : I → Kˣ) (q : K) :
    conjugate (tensorWeights u) (Reflection.scalarMatrix (A := A) (standardR q)) =
      Reflection.scalarMatrix (A := A) (standardR q) := by
  apply Matrix.ext
  intro i j
  rw [conjugate_apply]
  by_cases he : i = j
  · subst i
    simp
  by_cases hs : i = j.swap
  · subst i
    have h : tensorWeights u j.swap = tensorWeights u j := by
      simp [tensorWeights, mul_comm]
    rw [h]
    simp
  have hs' : i ≠ (j.2, j.1) := hs
  simp [Reflection.scalarMatrix, standardR_apply, he, hs']

private theorem conjugate_firstLeg (u : I → Kˣ) (L : Matrix I I A) :
    conjugate (tensorWeights u) (Reflection.firstLeg L) = Reflection.firstLeg (conjugate u L) := by
  apply Matrix.ext
  intro i j
  rw [conjugate_apply, Reflection.firstLeg, Reflection.firstLeg]
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h, ite_eq_left h, conjugate_apply]
    congr 1
    simp only [tensorWeights, ← Units.val_mul, ← h]
    congr 1
    simp [_root_.mul_inv_rev, mul_assoc]
  · simp [h]

/-- Diagonal conjugation preserves the standard reflection equation. -/
theorem conjugate_satisfies (u : I → Kˣ) (q : K) {L : Matrix I I A}
    (hL : Reflection.Satisfies (standardR q) L) :
    Reflection.Satisfies (standardR q) (conjugate u L) := by
  have h := congrArg (conjugate (tensorWeights u)) hL
  simp only [Reflection.relationLeft, Reflection.relationRight, conjugate_mul,
    conjugate_braid, conjugate_firstLeg] at h
  exact h

/-- Diagonal scaling of the universal reflection equation generators. -/
def torusHom (u : I → Kˣ) (q : K) :
    Reflection.Algebra (standardR (ι := I) q) →ₐ[K] Reflection.Algebra (standardR (ι := I) q) :=
  Reflection.lift _ _ (conjugate_satisfies u q (Reflection.generators_satisfy _))

@[simp] theorem torusHom_generators (u : I → Kˣ) (q : K) (i j : I) :
    torusHom u q (Reflection.generators (standardR q) i j) =
      ((u i : K) * (↑((u j)⁻¹) : K)) • Reflection.generators (standardR q) i j := by
  rw [torusHom, Reflection.lift_generators, conjugate_apply]

theorem torusHom_inv_comp (u : I → Kˣ) (q : K) :
    (torusHom (fun i => (u i)⁻¹) q).comp (torusHom u q) = AlgHom.id _ _ := by
  apply Reflection.hom_ext
  intro i j
  simp only [AlgHom.comp_apply, torusHom_generators, map_smul, smul_smul, inv_inv, AlgHom.id_apply]
  rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul]
  have he : (u i * (u j)⁻¹) * ((u i)⁻¹ * u j) = 1 := by rw [mul_mul_mul_comm]; simp
  simp [he]

/-- The diagonal torus acts on the standard reflection equation algebra. -/
def torusEquiv (u : I → Kˣ) (q : K) :
    Reflection.Algebra (standardR (ι := I) q) ≃ₐ[K] Reflection.Algebra (standardR (ι := I) q) :=
  AlgEquiv.ofAlgHom (torusHom u q) (torusHom (fun i => (u i)⁻¹) q)
    (by simpa only [inv_inv] using torusHom_inv_comp (fun i => (u i)⁻¹) q)
    (torusHom_inv_comp u q)

/-- Unit weights on a single distinguished coordinate. -/
def anchorWeights (m : I) (q : Kˣ) (i : I) : Kˣ :=
  if i = m then q⁻¹ ^ 2 else 1

omit [Fintype I] [LinearOrder I] in
private theorem scalar_mul (r : K) (x : A) : algebraMap K A r * x = r • x :=
  (Algebra.smul_def _ _).symm

omit [Fintype I] [LinearOrder I] in
private theorem mul_scalar (x : A) (r : K) : x * algebraMap K A r = r • x :=
  (Algebra.commutes r x).symm.trans (scalar_mul _ _)

/-- The first diagonal entry intertwines one-coordinate conjugation.
This formula is obtained from reflection equation entries with the
least index in the first tensor position on both sides. -/
theorem firstDiagonal_intertwines_entry (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    (L : Matrix I I A) (hL : Reflection.Satisfies (standardR (q : K)) L) (i j : I) :
    L m m * L i j = conjugate (anchorWeights m q) L i j * L m m := by
  let R : Matrix (I × I) (I × I) A := Reflection.scalarMatrix (standardR (q : K))
  let M := Reflection.firstLeg L * R * Reflection.firstLeg L
  have h : R * M = M * R := by
    have h' : Reflection.relationLeft (standardR (q : K)) L =
        Reflection.relationRight (standardR (q : K)) L := hL
    simpa only [Reflection.relationLeft, Reflection.relationRight, R, M, mul_assoc] using h'
  have hentry := congrArg (fun X : Matrix (I × I) (I × I) A => X (m, i) (m, j)) h
  change (R * M) (m, i) (m, j) = (M * R) (m, i) (m, j) at hentry
  rw [scalarBraid_mul_apply, mul_scalarBraid_apply] at hentry
  simp only [Prod.swap_prod_mk, M, R, firstLeg_sandwich_apply] at hentry
  have hmin (x : I) : ¬ x < m := not_lt_of_ge (hm x)
  simp only [diagWeight, hmin, ite_false, map_zero, mul_zero, zero_mul,
    Finset.sum_const_zero, ite_self, add_zero] at hentry
  rw [conjugate_apply]
  have hq := q.ne_zero
  have hqi : (q : K)⁻¹ * (q : K) = 1 := inv_mul_cancel₀ hq
  by_cases hi : i = m
  · subst i
    by_cases hj : j = m
    · subst j
      simp [anchorWeights]
    · have hmj : m < j := lt_of_le_of_ne (hm j) (Ne.symm hj)
      simp [swapWeight, hmj, Ne.symm hj, hmin, -map_sub] at hentry
      simp only [scalar_mul, mul_scalar, smul_mul_assoc] at hentry
      have he := congrArg ((q : K)⁻¹ • · : A → A) hentry
      simp only [smul_add, smul_smul, hqi, one_smul, mul_sub] at he
      simp only [anchorWeights, hj, ite_true, ite_false, inv_one, Units.val_one, mul_one,
        smul_mul_assoc, pow_two]
      linear_combination (norm := module) -he
  · by_cases hj : j = m
    · subst j
      have hmi : m < i := lt_of_le_of_ne (hm i) (Ne.symm hi)
      simp [swapWeight, hmi, hi, Ne.symm hi, -map_sub] at hentry
      simp only [scalar_mul, mul_scalar, smul_mul_assoc] at hentry
      have he := congrArg ((q : K) • · : A → A) hentry
      simp only [smul_add, smul_smul, mul_sub, mul_inv_cancel₀ hq] at he
      have hsc : (↑((anchorWeights m q m)⁻¹) : K) = (q : K) ^ 2 := by
        simp [anchorWeights, inv_pow]
      rw [show anchorWeights m q i = 1 by simp [anchorWeights, hi], Units.val_one,
        one_mul, hsc, smul_mul_assoc, pow_two]
      linear_combination (norm := module) -he
    · have hmi : m < i := lt_of_le_of_ne (hm i) (Ne.symm hi)
      have hmj : m < j := lt_of_le_of_ne (hm j) (Ne.symm hj)
      simp [swapWeight, hmi, hmj, hi, Ne.symm hi, Ne.symm hj, -map_sub] at hentry
      simp only [scalar_mul, mul_scalar, smul_mul_assoc, add_right_cancel_iff] at hentry
      simpa [anchorWeights, hi, hj] using hentry.symm

/-- The first diagonal generator, with its chosen least index. -/
def firstDiagonal (m : I) (q : K) : Reflection.Algebra (standardR (ι := I) q) :=
  Reflection.generators (standardR q) m m

/-- The first diagonal generator intertwines the torus automorphism on
the entire universal reflection equation algebra. -/
theorem firstDiagonal_intertwines (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    (z : Reflection.Algebra (standardR (ι := I) (q : K))) :
    firstDiagonal m (q : K) * z =
      torusHom (anchorWeights m q) (q : K) z * firstDiagonal m (q : K) := by
  let R := standardR (ι := I) (q : K)
  let τ := torusHom (anchorWeights m q) (q : K)
  let a := firstDiagonal m (q : K)
  change a * z = τ z * a
  obtain ⟨w, rfl⟩ : ∃ w, Reflection.quotientHom R w = z :=
    (Reflection.congruence R).mkₐ_surjective z
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes r a).symm
  | grade1 x =>
    change a * Reflection.generators R x.1 x.2 = τ (Reflection.generators R x.1 x.2) * a
    rw [show τ (Reflection.generators R x.1 x.2) =
      conjugate (anchorWeights m q) (Reflection.generators R) x.1 x.2 by
        rw [conjugate_apply]
        exact torusHom_generators (anchorWeights m q) (q : K) x.1 x.2]
    exact firstDiagonal_intertwines_entry m hm q _ (Reflection.generators_satisfy R) _ _
  | mul x y hx hy =>
    simp only [map_mul]
    rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  | add x y hx hy =>
    rw [map_add, map_add, mul_add, add_mul, hx, hy]

/-- The displacement of a central element under this conjugation is
right-annihilated by the first diagonal generator. -/
theorem center_displacement_mul_firstDiagonal (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    {z : Reflection.Algebra (standardR (ι := I) (q : K))}
    (hz : z ∈ Subalgebra.center K _) :
    (torusHom (anchorWeights m q) (q : K) z - z) * firstDiagonal m (q : K) = 0 := by
  rw [sub_mul, ← firstDiagonal_intertwines m hm q z,
    Subalgebra.mem_center_iff.mp hz, sub_self]

/-- Cancellation by the first diagonal entry forces central elements
to be fixed by the distinguished one-coordinate conjugation. -/
theorem center_fixed_of_firstDiagonal_cancel (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    (hreg : Function.Injective (· * firstDiagonal m (q : K)))
    {z : Reflection.Algebra (standardR (ι := I) (q : K))}
    (hz : z ∈ Subalgebra.center K _) :
    torusHom (anchorWeights m q) (q : K) z = z := by
  apply hreg
  exact (firstDiagonal_intertwines m hm q z).symm.trans
    (Subalgebra.mem_center_iff.mp hz (firstDiagonal m (q : K)))

/-- After applying a representation in which the first diagonal entry
is invertible, the two images of every central element agree. -/
theorem map_center_fixed_of_firstDiagonal_isUnit (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    (f : Reflection.Algebra (standardR (ι := I) (q : K)) →ₐ[K] A)
    (hunit : IsUnit (f (firstDiagonal m (q : K))))
    {z : Reflection.Algebra (standardR (ι := I) (q : K))}
    (hz : z ∈ Subalgebra.center K _) :
    f (torusHom (anchorWeights m q) (q : K) z) = f z :=
  hunit.mul_left_inj.mp (by
    simpa only [map_mul] using congrArg f
      ((firstDiagonal_intertwines m hm q z).symm.trans
        (Subalgebra.mem_center_iff.mp hz (firstDiagonal m (q : K)))))

omit [Fintype I] [LinearOrder I] in
/-- Every normalized quantum trace power is fixed by diagonal conjugation. -/
theorem torusHom_powerSum (n : ℕ) (u : Fin n → Kˣ) (q : K) (k : ℕ) :
    torusHom u q (standardPowerSum1995 q (Reflection.generators (standardR q)) k) =
      standardPowerSum1995 q (Reflection.generators (standardR q)) k := by
  let L : Matrix (Fin n) (Fin n) (Reflection.Algebra (standardR (ι := Fin n) q)) :=
    Reflection.generators (standardR q)
  have hL : L.map (torusHom u q) = conjugate u L := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, conjugate_apply, L, torusHom_generators]
  change torusHom u q (standardPowerSum1995 q L k) = standardPowerSum1995 q L k
  have hpow : (L ^ k).map (torusHom u q) = (L.map (torusHom u q)) ^ k :=
    Matrix.map_pow L (torusHom u q).toRingHom k
  unfold standardPowerSum1995 standardTrace1995
  rw [map_mul, AlgHom.commutes, Trace.weighted_map, hpow, hL,
    ← conjugate_pow, Trace.weighted_diagonal, Trace.weighted_diagonal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [conjugate_apply]
  simp

omit [Fintype I] [LinearOrder I] in
/-- All standard characteristic minors are fixed by the full diagonal torus. -/
theorem torusHom_minor {q : K} (hq : q ≠ 0) (n : ℕ) (u : Fin (n + 1) → Kˣ)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0)
    {k : ℕ} (hk : k ≤ n + 1) :
    let L := Reflection.generators (standardR (ι := Fin (n + 1)) q)
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    torusHom u q (σ k) = σ k := by
  intro L σ
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact map_one (torusHom u q)
  let P := AlgHom.equalizer (torusHom u q) (AlgHom.id _ _)
  have hsub : Algebra.adjoin K (degreeValues σ (n + 1)) ≤ P := by
    have h := standardAdjoin_all_eq hq n L (Reflection.generators_satisfy _) hdiag hw
    change Algebra.adjoin K _ = Algebra.adjoin K (degreeValues σ (n + 1)) at h
    rw [← h]
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    exact torusHom_powerSum (n + 1) u q j
  exact hsub (Algebra.subset_adjoin ⟨k, hpos, hk, rfl⟩)

end QuantumCharacteristicIdentities.StandardCenterTorus
