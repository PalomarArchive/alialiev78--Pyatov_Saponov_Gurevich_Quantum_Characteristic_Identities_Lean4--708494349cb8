module

public import QuantumCharacteristicIdentities.ClassicalLimit
public import QuantumCharacteristicIdentities.StandardPoissonCyclic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Polynomial invariants of matrix conjugation from cyclic matrices -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators Polynomial Matrix

universe u

noncomputable section

variable {K : Type u} [Field K] [CharZero K]

/-- The companion matrix with subdiagonal ones and specified last column. -/
def companionFromCoeffs {B : Type*} [CommRing B] {n : ℕ}
    (c : Fin (n + 1) → B) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  Matrix.of fun i j => if j = Fin.last n then -c i else if i.val = j.val + 1 then 1 else 0

theorem companionFromCoeffs_map {B C : Type*} [CommRing B] [CommRing C] {n : ℕ}
    (c : Fin (n + 1) → B) (f : B →+* C) :
    (companionFromCoeffs c).map f = companionFromCoeffs (f ∘ c) := by
  apply Matrix.ext
  intro i j
  simp only [companionFromCoeffs, Matrix.map_apply, Matrix.of_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Cayley–Hamilton gives the last column of the cyclic matrix form. -/
theorem matrixKrylov_charpoly_intertwine {B : Type*} [CommRing B] {n : ℕ}
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) (v : Fin (n + 1) → B) :
    L * matrixKrylov L v =
      matrixKrylov L v * companionFromCoeffs (fun i => L.charpoly.coeff i.val) := by
  nontriviality B
  have hm (i j : Fin (n + 1)) : (L * matrixKrylov L v) i j = (L ^ (j.val + 1) *ᵥ v) i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  have hch : ∑ k : Fin (n + 1), L.charpoly.coeff k.val • L ^ k.val + L ^ (n + 1) = 0 := by
    have hdegree : L.charpoly.natDegree = n + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hcoeff : L.charpoly.coeff (n + 1) = 1 := by
      simpa only [hdegree] using L.charpoly_monic.coeff_natDegree
    have h := (congrArg (Polynomial.aeval L)
      (L.charpoly.as_sum_range_C_mul_X_pow' (show L.charpoly.natDegree < n + 2 by omega))).symm.trans
        (Matrix.aeval_self_charpoly L)
    simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      ← Algebra.smul_def] at h
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, hcoeff, one_smul] at h
    exact h
  apply Matrix.ext
  intro i j
  rw [hm, Matrix.mul_apply]
  by_cases hj : j = Fin.last n
  · subst j
    have hvec := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) B => M *ᵥ v) hch
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.zero_mulVec] at hvec
    simp only [Matrix.smul_mulVec] at hvec
    have h := congrFun hvec i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    simp only [Fin.val_last, matrixKrylov, companionFromCoeffs, Matrix.of_apply, ite_true,
      mul_neg, mul_comm _ (L.charpoly.coeff _)]
    rw [Finset.sum_neg_distrib]
    rw [add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  · have hlt : j.val + 1 < n + 1 := by
      have hj' : j.val ≠ n := fun h => hj (Fin.ext h)
      have := j.isLt
      omega
    let k : Fin (n + 1) := ⟨j.val + 1, hlt⟩
    rw [Finset.sum_eq_single k]
    · simp [companionFromCoeffs, matrixKrylov, hj, k]
    · intro b _ hb
      have hne : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
      simp [companionFromCoeffs, hj, hne]
    · simp

/-- Evaluate a polynomial on the lower coefficients of the characteristic polynomial. -/
def charpolyCoeffHom (K : Type u) [Field K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n × Fin n) K :=
  MvPolynomial.aeval fun i => (matrixCoordinates K n).charpoly.coeff i.val

/-- Polynomial conjugation invariance tested after extending the scalar field. -/
def IsMatrixConjugationInvariant {n : ℕ} (p : MvPolynomial (Fin n × Fin n) K) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F]
    (P : (Matrix (Fin n) (Fin n) F)ˣ) (L : Matrix (Fin n) (Fin n) F),
    MvPolynomial.aeval (fun ij =>
        ((↑(P⁻¹) : Matrix (Fin n) (Fin n) F) * L * (P : Matrix (Fin n) (Fin n) F)) ij.1 ij.2) p =
      MvPolynomial.aeval (fun ij => L ij.1 ij.2) p

/-- A polynomial invariant of conjugation is a polynomial in the characteristic coefficients. -/
theorem exists_charpolyCoeffHom_eq_of_isMatrixConjugationInvariant (n : ℕ)
    (p : MvPolynomial (Fin (n + 1) × Fin (n + 1)) K)
    (hp : IsMatrixConjugationInvariant p) :
    ∃ r : MvPolynomial (Fin (n + 1)) K, charpolyCoeffHom K (n + 1) r = p := by
  let I := Fin (n + 1)
  let S := MvPolynomial (I × I) K
  let F := FractionRing S
  let G := matrixCoordinates K (n + 1)
  let L := matrixGeneric K (n + 1)
  let V := matrixKrylov L (fun _ => 1)
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr matrixKrylov_generic_det_ne_zero
  let hP := (Matrix.isUnit_iff_isUnit_det V).mpr hV
  let P := hP.unit
  have hC : (↑(P⁻¹) : Matrix I I F) * L * (P : Matrix I I F) =
      companionFromCoeffs fun i => L.charpoly.coeff i.val := by
    have h : L * (P : Matrix I I F) = (P : Matrix I I F) *
        companionFromCoeffs (fun i => L.charpoly.coeff i.val) := by
      rw [hP.unit_spec]
      exact matrixKrylov_charpoly_intertwine L (fun _ => 1)
    rw [mul_assoc, h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let H := companionFromCoeffs fun j : I => (MvPolynomial.X j : MvPolynomial I K)
  refine ⟨MvPolynomial.aeval (fun ij => H ij.1 ij.2) p, ?_⟩
  apply IsFractionRing.injective S F
  have hG : MvPolynomial.aeval (fun ij => L ij.1 ij.2) =
      (IsScalarTower.toAlgHom K S F : S →ₐ[K] F) := by
    apply MvPolynomial.algHom_ext
    intro ⟨i, j⟩
    rw [MvPolynomial.aeval_X]
    rfl
  have hmap : H.map (((IsScalarTower.toAlgHom K S F).comp (charpolyCoeffHom K (n + 1))).toRingHom) =
      companionFromCoeffs (fun i => L.charpoly.coeff i.val) := by
    unfold H
    rw [companionFromCoeffs_map]
    congr 1
    funext j
    change ((IsScalarTower.toAlgHom K S F).comp (charpolyCoeffHom K (n + 1))) (MvPolynomial.X j) = _
    rw [AlgHom.comp_apply, charpolyCoeffHom, MvPolynomial.aeval_X]
    change algebraMap S F (G.charpoly.coeff j.val) = _
    dsimp only [L, matrixGeneric]
    rw [Matrix.charpoly_map, Polynomial.coeff_map]
  have hf : ((IsScalarTower.toAlgHom K S F).comp (charpolyCoeffHom K (n + 1))).comp
      (MvPolynomial.aeval fun ij : I × I => H ij.1 ij.2) = MvPolynomial.aeval
        (fun ij : I × I => (companionFromCoeffs fun i => L.charpoly.coeff i.val) ij.1 ij.2) := by
    apply MvPolynomial.algHom_ext
    intro ⟨i, j⟩
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact congrArg (fun M : Matrix I I F => M i j) hmap
  change (((IsScalarTower.toAlgHom K S F).comp (charpolyCoeffHom K (n + 1))).comp
      (MvPolynomial.aeval fun ij : I × I => H ij.1 ij.2)) p = (IsScalarTower.toAlgHom K S F) p
  rw [hf, ← hG, ← hC]
  exact hp F P L

end

end QuantumCharacteristicIdentities
