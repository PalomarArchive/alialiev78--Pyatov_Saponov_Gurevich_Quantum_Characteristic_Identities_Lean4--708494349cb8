module

public import QuantumCharacteristicIdentities.EvenRankNewton
public import QuantumCharacteristicIdentities.Reflection
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Reflection matrices on tensor words for a general Hecke braid

The word has letter zero acting by the reflection matrix on the first
position. The positive letters act by the scalar braid on neighboring
positions. We separate the first position from the remaining word so that
the same coordinates can be used for partial traces and top tensors.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K A I : Type*} [Ring A] [Fintype I] [DecidableEq I]

section CoefficientRing

variable [CommRing K] [Algebra K A]

/-- Separate the head coordinate of a scalar tensor matrix and extend its
entries to the coefficient algebra. -/
noncomputable def genericTensorMatrixHom (n : ℕ) :
    Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K →ₐ[K]
      Matrix (I × (Fin n → I)) (I × (Fin n → I)) A :=
  (Algebra.ofId K A).mapMatrix.comp
    (Matrix.reindexAlgEquiv K K (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm).toAlgHom

@[simp] theorem genericTensorMatrixHom_apply (n : ℕ)
    (M : Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K) (a b : I × (Fin n → I)) :
    genericTensorMatrixHom (A := A) n M a b =
      algebraMap K A (M (Fin.cons a.1 a.2) (Fin.cons b.1 b.2)) := rfl

/-- The generator `L` and the scalar braid generators in head and tail coordinates. -/
noncomputable def genericMatrixWord (R : Matrix (I × I) (I × I) K) (n : ℕ)
    (L : Matrix I I A) (i : ℕ) : Matrix (I × (Fin n → I)) (I × (Fin n → I)) A :=
  Nat.casesOn i (Trace.liftFirst L)
    (fun k => genericTensorMatrixHom n (tensorAdjacent R (n + 1) k))

@[simp] theorem genericMatrixWord_zero (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A) :
    genericMatrixWord R n L 0 = Trace.liftFirst L := rfl

@[simp] theorem genericMatrixWord_succ (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A)
    (i : ℕ) : genericMatrixWord R n L (i + 1) = genericTensorMatrixHom n (tensorAdjacent R (n + 1) i) := rfl

/-- The word is natural under a change of coefficient algebra. -/
theorem genericMatrixWord_map {B : Type*} [Ring B] [Algebra K B]
    (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A) (f : A →ₐ[K] B) (i : ℕ) :
    (genericMatrixWord R n L i).map f = genericMatrixWord R n (L.map f) i := by
  cases i with
  | zero =>
    ext a b
    by_cases h : a.2 = b.2 <;> simp [Trace.liftFirst, h]
  | succ i =>
    ext a b
    simp only [Matrix.map_apply, genericMatrixWord_succ, genericTensorMatrixHom_apply, AlgHom.commutes]

end CoefficientRing

variable [Field K] [Algebra K A]

theorem genericMatrixWord_quad (q : K) (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A)
    (hquad : R * R = 1 + (q - q⁻¹) • R) (i : ℕ) (hi : 0 < i) (hn : i < n + 1) :
    genericMatrixWord R n L i * genericMatrixWord R n L i =
      1 + (q - q⁻¹) • genericMatrixWord R n L i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h := tensorAdjacent_quad R (q - q⁻¹) hquad (n := n + 1) (i := i) (by omega)
  simpa only [genericMatrixWord_succ, map_mul, map_add, map_one, map_smul] using
    congrArg (genericTensorMatrixHom (A := A) n) h

theorem genericMatrixWord_braid (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (i : ℕ) (hi : 0 < i) (hn : i + 1 < n + 1) :
    genericMatrixWord R n L i * genericMatrixWord R n L (i + 1) * genericMatrixWord R n L i =
      genericMatrixWord R n L (i + 1) * genericMatrixWord R n L i * genericMatrixWord R n L (i + 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h := tensorAdjacent_braid R hbraid (n := n + 1) (i := i) (by omega)
  simpa only [genericMatrixWord_succ, map_mul] using congrArg (genericTensorMatrixHom (A := A) n) h

/-- A braid past the head leaves that tensor coordinate fixed. -/
theorem genericMatrixWord_later_apply (R : Matrix (I × I) (I × I) K) (n i : ℕ)
    (L : Matrix I I A) (a b : I) (u v : Fin n → I) :
    genericMatrixWord R n L (i + 2) (a, u) (b, v) =
      if a = b then algebraMap K A (tensorAdjacent R n i u v) else 0 := by
  rw [show i + 2 = (i + 1) + 1 from rfl, genericMatrixWord_succ, genericTensorMatrixHom_apply,
    ← tensorHeadLift_tensorAdjacent R n i, tensorHeadLift_apply]
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

private theorem genericMatrixWord_later_commute_first (R : Matrix (I × I) (I × I) K) (n i : ℕ)
    (L : Matrix I I A) : Commute (genericMatrixWord R n L 0) (genericMatrixWord R n L (i + 2)) := by
  show genericMatrixWord R n L 0 * genericMatrixWord R n L (i + 2) =
    genericMatrixWord R n L (i + 2) * genericMatrixWord R n L 0
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, genericMatrixWord_zero, Trace.liftFirst,
    genericMatrixWord_later_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Algebra.commutes _ _).symm

/-- Generators with disjoint supports commute, including the first leg of `L`. -/
theorem genericMatrixWord_distant (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A)
    (i j : ℕ) (hij : i + 1 < j) (hj : j < n + 1) :
    Commute (genericMatrixWord R n L i) (genericMatrixWord R n L j) := by
  cases i with
  | zero =>
    obtain ⟨j, hj'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [hj', Nat.add_comm]
    exact genericMatrixWord_later_commute_first R n j L
  | succ i =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have h := tensorAdjacent_distant R (n := n + 1) (i := i) (j := j) (by omega) (by omega)
    simpa only [genericMatrixWord_succ] using h.map (genericTensorMatrixHom (A := A) n)

/-- Split the first pair from the tail before adjoining it to the first-leg coordinates. -/
def genericPairEquiv (n : ℕ) : (I × I) × (Fin n → I) ≃ I × (Fin (n + 1) → I) :=
  (Equiv.prodAssoc I I (Fin n → I)).trans
    ((Equiv.refl I).prodCongr (Fin.consEquiv (fun _ : Fin (n + 1) => I)))

/-- The first braid acts on the first pair and as the identity on the remaining word. -/
theorem genericMatrixWord_one_reindex (R : Matrix (I × I) (I × I) K) (n : ℕ)
    (L : Matrix I I A) : genericMatrixWord R (n + 1) L 1 =
      Matrix.reindexAlgEquiv K A (genericPairEquiv (I := I) n)
        (Trace.liftFirst (Reflection.scalarMatrix (A := A) R) :
          Matrix ((I × I) × (Fin n → I)) ((I × I) × (Fin n → I)) A) := by
  ext x y
  obtain ⟨⟨⟨a, b⟩, u⟩, rfl⟩ := (genericPairEquiv (I := I) n).surjective x
  obtain ⟨⟨⟨c, d⟩, v⟩, rfl⟩ := (genericPairEquiv (I := I) n).surjective y
  rw [genericMatrixWord_succ, genericTensorMatrixHom_apply]
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change algebraMap K A (R (a, b) (c, d) * (1 : Matrix (Fin n → I) (Fin n → I) K) u v) =
    (if u = v then algebraMap K A (R (a, b) (c, d)) else 0)
  by_cases h : u = v <;> simp [Matrix.one_apply, h]

private theorem genericMatrixWord_zero_reindex (R : Matrix (I × I) (I × I) K) (n : ℕ)
    (L : Matrix I I A) : genericMatrixWord R (n + 1) L 0 =
      Matrix.reindexAlgEquiv K A (genericPairEquiv (I := I) n)
        (Trace.liftFirst (Reflection.firstLeg L) :
          Matrix ((I × I) × (Fin n → I)) ((I × I) × (Fin n → I)) A) := by
  ext x y
  obtain ⟨⟨⟨a, b⟩, u⟩, rfl⟩ := (genericPairEquiv (I := I) n).surjective x
  obtain ⟨⟨⟨c, d⟩, v⟩, rfl⟩ := (genericPairEquiv (I := I) n).surjective y
  simp only [genericMatrixWord_zero, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change (if (Fin.cons b u : Fin (n + 1) → I) = Fin.cons d v then L a c else 0) =
    (if u = v then (if b = d then L a c else 0) else 0)
  by_cases h : u = v <;> simp [Fin.cons_inj, h]

/-- The reflection relation on a pair persists after adjoining any tensor tail. -/
theorem genericMatrixWord_reflection (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A)
    (h : Reflection.Satisfies R L) (hn : 1 < n + 1) :
    genericMatrixWord R n L 1 * genericMatrixWord R n L 0 * genericMatrixWord R n L 1 *
      genericMatrixWord R n L 0 = genericMatrixWord R n L 0 * genericMatrixWord R n L 1 *
        genericMatrixWord R n L 0 * genericMatrixWord R n L 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [genericMatrixWord_zero_reindex, genericMatrixWord_one_reindex, ← map_mul, ← Trace.liftFirst_mul]
  exact congrArg (fun M => Matrix.reindexAlgEquiv K A (genericPairEquiv (I := I) n)
    (Trace.liftFirst M : Matrix ((I × I) × (Fin n → I)) ((I × I) × (Fin n → I)) A)) h

/-- Both the scalar and algebra-valued constructions use the same canonical top projector. -/
theorem genericMatrixWord_top_eq (q : K) (R : Matrix (I × I) (I × I) K) (n : ℕ) (L : Matrix I I A) :
    Trace.mapScalar (tensorTopProjector R q n) =
      Hecke.antisymmetrizer (fun k => (-q : K) • genericMatrixWord R n L (k + 1)) (q ^ 2) (n + 1) := by
  change genericTensorMatrixHom (A := A) n (tensorProjector R q (n + 1)) = _
  rw [tensorProjector, Hecke.antisymmetrizer_map]
  simp only [map_smul, genericMatrixWord_succ]

/-- The normalized Hecke system associated with the matrix reflection word. -/
noncomputable def genericMatrixSystem (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (L : Matrix I I A) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Hecke.System K (Matrix (I × (Fin n → I)) (I × (Fin n → I)) A) (q ^ 2) n :=
  Hecke.System.ofBraid q hq (fun i => genericMatrixWord R n L (i + 1))
    (fun i hi => genericMatrixWord_quad q R n L hquad (i + 1) (by omega) (by omega))
    (fun i hi => genericMatrixWord_braid R n L hbraid (i + 1) (by omega) (by omega))
    (fun i j hij hj => genericMatrixWord_distant R n L (i + 1) (j + 1) (by omega) (by omega))

@[simp] theorem genericMatrixSystem_T (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (L : Matrix I I A) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) (i : ℕ) :
    (genericMatrixSystem q hq R n L hquad hbraid).T i = (-q : K) • genericMatrixWord R n L (i + 1) := rfl

theorem genericMatrixSystem_originalGenerator (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (L : Matrix I I A) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) (i : ℕ) :
    (genericMatrixSystem q hq R n L hquad hbraid).originalGenerator q i = genericMatrixWord R n L (i + 1) := by
  rw [Hecke.System.originalGenerator, genericMatrixSystem_T, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul]

theorem genericMatrixSystem_top_eq (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (L : Matrix I I A) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Trace.mapScalar (tensorTopProjector R q n) =
      Hecke.antisymmetrizer (genericMatrixSystem q hq R n L hquad hbraid).T (q ^ 2) (n + 1) :=
  genericMatrixWord_top_eq q R n L

theorem genericMatrixSystem_commute_first (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (L : Matrix I I A) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) (i : ℕ) (hi : 0 < i) (hn : i < n) :
    Commute ((genericMatrixSystem q hq R n L hquad hbraid).T i) (Trace.liftFirst L) := by
  have h := (genericMatrixWord_distant R n L 0 (i + 1) (by omega) (by omega)).symm.eq
  rw [genericMatrixWord_zero] at h
  change _ * _ = _ * _
  rw [genericMatrixSystem_T, Matrix.smul_mul, Matrix.mul_smul, h]

theorem genericMatrixSystem_reflection (q : K) (hq : q ≠ 0) (R : Matrix (I × I) (I × I) K)
    (n : ℕ) (L : Matrix I I A) (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) (h : Reflection.Satisfies R L) :
    let T := (genericMatrixSystem q hq R n L hquad hbraid).T
    let M : Matrix (I × (Fin n → I)) (I × (Fin n → I)) A := Trace.liftFirst L
    T 0 * M * T 0 * M = M * T 0 * M * T 0 := by
  simp only [genericMatrixSystem_T, Nat.zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  cases n with
  | zero => simp [tensorAdjacent]
  | succ n =>
    have he := genericMatrixWord_reflection R (n + 1) L h (by omega)
    rw [genericMatrixWord_zero] at he
    rw [he]

end QuantumCharacteristicIdentities
