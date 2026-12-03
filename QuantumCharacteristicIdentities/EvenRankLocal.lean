module

public import QuantumCharacteristicIdentities.EvenRankTensor
public import QuantumCharacteristicIdentities.Antisymmetrizer
import Mathlib.Algebra.Ring.GeomSum

/-! # Local Hecke generators on tensor words

The two-letter matrix and the Yang–Baxter equation on three letters
become the local relations on every tensor word.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Read the three letters of a tensor word as a right-associated triple. -/
def tensorTripleEquiv : (Fin 3 → I) ≃ I × I × I :=
  (Fin.consEquiv (fun _ : Fin 3 => I)).symm.trans
    ((Equiv.refl I).prodCongr (finTwoArrowEquiv I))

omit [Fintype I] [DecidableEq I] in
@[simp] theorem tensorTripleEquiv_apply (u : Fin 3 → I) :
    tensorTripleEquiv u = (u 0, u 1, u 2) := rfl

/-- The local operator on the two-letter tensor word is the original R-matrix. -/
theorem tensorAdjacent_two (R : Matrix (I × I) (I × I) K) :
    tensorAdjacent R 2 0 = Matrix.reindexAlgEquiv K K (finTwoArrowEquiv I).symm R := by
  ext u v
  have hw : wordAgreeExceptPair 0 u v := by
    intro j h₀ h₁
    omega
  rw [tensorAdjacent_apply_of_bound R (by decide), ite_eq_left hw]
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem wordAgreeExceptPair_three_zero (u v : Fin 3 → I) :
    wordAgreeExceptPair 0 u v ↔ u 2 = v 2 := by
  constructor
  · intro h
    exact h 2 (by decide) (by decide)
  · intro h j h₀ h₁
    have e : j = 2 := Fin.ext (by omega)
    simpa [e] using h

omit [Fintype I] [DecidableEq I] in
private theorem wordAgreeExceptPair_three_one (u v : Fin 3 → I) :
    wordAgreeExceptPair 1 u v ↔ u 0 = v 0 := by
  constructor
  · intro h
    exact h 0 (by decide) (by decide)
  · intro h j h₁ h₂
    have e : j = 0 := Fin.ext (by omega)
    simpa [e] using h

/-- The first local generator on three letters, in the pair-matrix coordinates. -/
theorem tensorAdjacent_three_zero (R : Matrix (I × I) (I × I) K) :
    tensorAdjacent R 3 0 =
      Matrix.reindexAlgEquiv K K (tensorTripleEquiv (I := I)).symm (Trace.firstPair R) := by
  ext u v
  rw [tensorAdjacent_apply_of_bound R (by decide)]
  change (if wordAgreeExceptPair 0 u v then R (u 0, u 1) (v 0, v 1) else 0) =
    (if u 2 = v 2 then R (u 0, u 1) (v 0, v 1) else 0)
  simp only [wordAgreeExceptPair_three_zero]

/-- The second local generator on three letters, in the pair-matrix coordinates. -/
theorem tensorAdjacent_three_one (R : Matrix (I × I) (I × I) K) :
    tensorAdjacent R 3 1 =
      Matrix.reindexAlgEquiv K K (tensorTripleEquiv (I := I)).symm (Trace.lastPair R) := by
  ext u v
  rw [tensorAdjacent_apply_of_bound R (by decide)]
  change (if wordAgreeExceptPair 1 u v then R (u 1, u 2) (v 1, v 2) else 0) =
    (if u 0 = v 0 then R (u 1, u 2) (v 1, v 2) else 0)
  simp only [wordAgreeExceptPair_three_one]

private theorem tensorAdjacent_quad_two (R : Matrix (I × I) (I × I) K) (δ : K)
    (hquad : R * R = 1 + δ • R) :
    tensorAdjacent R 2 0 * tensorAdjacent R 2 0 = 1 + δ • tensorAdjacent R 2 0 := by
  simpa only [tensorAdjacent_two, map_mul, map_add, map_smul, map_one] using
    congrArg (Matrix.reindexAlgEquiv K K (finTwoArrowEquiv I).symm) hquad

private theorem tensorAdjacent_braid_three (R : Matrix (I × I) (I × I) K)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    tensorAdjacent R 3 0 * tensorAdjacent R 3 1 * tensorAdjacent R 3 0 =
      tensorAdjacent R 3 1 * tensorAdjacent R 3 0 * tensorAdjacent R 3 1 := by
  simpa only [tensorAdjacent_three_zero, tensorAdjacent_three_one, map_mul] using
    congrArg (Matrix.reindexAlgEquiv K K (tensorTripleEquiv (I := I)).symm) hbraid

/-- The local quadratic relation on arbitrary tensor words. -/
theorem tensorAdjacent_quad (R : Matrix (I × I) (I × I) K) (δ : K)
    (hquad : R * R = 1 + δ • R) {n i : ℕ} (hi : i + 1 < n) :
    tensorAdjacent R n i * tensorAdjacent R n i = 1 + δ • tensorAdjacent R n i := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ n by omega)
  let f := (tensorRightLift (K := K) (I := I) (i + 2) b).comp (tensorLeftLift i 2)
  have hf : f (tensorAdjacent R 2 0) = tensorAdjacent R (i + 2 + b) i := by
    change tensorRightLift (i + 2) b (tensorLeftLift i 2 (tensorAdjacent R 2 0)) = _
    rw [tensorLeftLift_adjacent R i 2 0 (by decide)]
    exact tensorRightLift_adjacent R (i + 2) b i (by omega)
  simpa only [map_mul, map_add, map_one, map_smul, hf] using
    congrArg f (tensorAdjacent_quad_two R δ hquad)

/-- The Yang–Baxter equation on three letters gives the braid relation at
every adjacent pair of local generators. -/
theorem tensorAdjacent_braid (R : Matrix (I × I) (I × I) K)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) {n i : ℕ} (hi : i + 2 < n) :
    tensorAdjacent R n i * tensorAdjacent R n (i + 1) * tensorAdjacent R n i =
      tensorAdjacent R n (i + 1) * tensorAdjacent R n i * tensorAdjacent R n (i + 1) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show i + 3 ≤ n by omega)
  let f := (tensorRightLift (K := K) (I := I) (i + 3) b).comp (tensorLeftLift i 3)
  have hf (j : ℕ) (hj : j + 1 < 3) :
      f (tensorAdjacent R 3 j) = tensorAdjacent R (i + 3 + b) (i + j) := by
    change tensorRightLift (i + 3) b (tensorLeftLift i 3 (tensorAdjacent R 3 j)) = _
    rw [tensorLeftLift_adjacent R i 3 j hj,
      tensorRightLift_adjacent R (i + 3) b (i + j) (by omega)]
  simpa only [map_mul, hf 0 (by decide), hf 1 (by decide), Nat.add_zero] using
    congrArg f (tensorAdjacent_braid_three R hbraid)

/-- Local operators on disjoint adjacent pairs commute. -/
theorem tensorAdjacent_distant (R : Matrix (I × I) (I × I) K)
    {n i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < n) :
    Commute (tensorAdjacent R n i) (tensorAdjacent R n j) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ n by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ j by omega)
  rw [← tensorRightLift_adjacent R (i + 2) b i (by omega),
    ← tensorLeftLift_adjacent R (i + 2) b k (by omega)]
  exact tensorLifts_commute (i + 2) b _ _

/-- The normalized Hecke system on words of length n. -/
noncomputable def tensorHeckeSystem (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Hecke.System K (Matrix (Fin n → I) (Fin n → I) K) (q ^ 2) (n - 1) :=
  Hecke.System.ofBraid q hq (tensorAdjacent R n)
    (fun i hi => tensorAdjacent_quad R (q - q⁻¹) hquad (by omega))
    (fun i hi => tensorAdjacent_braid R hbraid (by omega))
    (fun i j hij hj => tensorAdjacent_distant R hij (by omega))

/-- The last nonzero antisymmetrizer of a closed Hecke braiding has rank
one. Only the relations on two and three letters, the nonvanishing
normalizers, and the two tensor projector conditions are required. -/
theorem tensorProjector_rank_one (R : Matrix (I × I) (I × I) K) (q : K) (hq : q ≠ 0)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R)) (p : ℕ) (hp : 0 < p)
    (hn : ∀ k < p + 1, Hecke.geometric (q ^ 2) (k + 1) ≠ 0)
    (hne : tensorProjector R q p ≠ 0) (hnext : tensorProjector R q (p + 1) = 0) :
    Module.finrank K (LinearMap.range (tensorProjector R q p).mulVecLin) = 1 :=
  tensorProjector_rank_one_of_system R q hq p hp (tensorHeckeSystem q hq R (p + p) hquad hbraid)
    rfl hclosed hn hne hnext

/-- The non-root-of-unity condition in the paper gives all the geometric
normalizers needed for the rank-one conclusion. -/
theorem tensorProjector_rank_one_of_not_root_of_unity
    (R : Matrix (I × I) (I × I) K) (q : K) (hq : q ≠ 0)
    (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R)) (p : ℕ) (hp : 0 < p)
    (hne : tensorProjector R q p ≠ 0) (hnext : tensorProjector R q (p + 1) = 0) :
    Module.finrank K (LinearMap.range (tensorProjector R q p).mulVecLin) = 1 := by
  apply tensorProjector_rank_one R q hq hquad hbraid hclosed p hp _ hne hnext
  intro k _ hz
  have h : Hecke.geometric (q ^ 2) (k + 1) * (q ^ 2 - 1) = (q ^ 2) ^ (k + 1) - 1 :=
    geom_sum_mul _ _
  rw [hz, zero_mul, ← pow_mul] at h
  exact horder (2 * (k + 1)) (by omega) (sub_eq_zero.mp h.symm)

end QuantumCharacteristicIdentities
