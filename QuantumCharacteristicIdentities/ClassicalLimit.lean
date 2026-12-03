module

public import QuantumCharacteristicIdentities.StandardCharacteristic
public import QuantumCharacteristicIdentities.StandardGenericComparison
public import QuantumCharacteristicIdentities.RTTConventions
public import QuantumCharacteristicIdentities.SpecialLinear
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Vandermonde

/-! # The standard braiding and trace at the classical parameter -/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A]

/-- The standard braiding specializes to the permutation of the two factors. -/
theorem standardR_one_apply [LinearOrder ι] (a b : ι × ι) :
    standardR (1 : K) a b = if a = b.swap then 1 else 0 := by
  simp [standardR_apply, Prod.swap]

theorem standardTrace1995_one {n : ℕ} (X : Matrix (Fin n) (Fin n) A) :
    standardTrace1995 (1 : K) X = Matrix.trace X := by
  rw [standardTrace1995, Trace.weighted_diagonal]
  simp [standardDEntry, Matrix.trace]

theorem standardTrace1997_one {n : ℕ} (X : Matrix (Fin n) (Fin n) A) :
    standardTrace1997 (1 : K) X = Matrix.trace X := by
  rw [standardTrace1997_eq 1 one_ne_zero, standardTrace1995_one]
  simp

theorem standardPowerSum1995_one {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (k : ℕ) :
    standardPowerSum1995 (1 : K) L k = Matrix.trace (L ^ k) := by
  simp [standardPowerSum1995, standardTrace1995_one]

theorem conjugate_firstLeg_standardR_one [Fintype ι] [LinearOrder ι] (L : Matrix ι ι A) :
    Reflection.scalarMatrix (standardR (1 : K)) * Reflection.firstLeg L *
      Reflection.scalarMatrix (standardR (1 : K)) = Trace.liftSecond L := by
  have hF (a b : ι × ι) :
      (Reflection.scalarMatrix (A := A) (standardR (1 : K))) a b =
        if b = a.swap then 1 else 0 := by
    have hs : a = b.swap ↔ b = a.swap :=
      ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    by_cases hb : b = a.swap <;> simp [Reflection.scalarMatrix, standardR_one_apply, hs, hb]
  have hl (M : Matrix (ι × ι) (ι × ι) A) (a b : ι × ι) :
      (Reflection.scalarMatrix (standardR (1 : K)) * M : Matrix (ι × ι) (ι × ι) A) a b = M a.swap b := by
    simp [Matrix.mul_apply, hF, ite_mul]
  have hr (M : Matrix (ι × ι) (ι × ι) A) (a b : ι × ι) :
      (M * Reflection.scalarMatrix (standardR (1 : K)) : Matrix (ι × ι) (ι × ι) A) a b = M a b.swap := by
    have hr (i : ι × ι) :
        (Reflection.scalarMatrix (A := A) (standardR (1 : K))) i b =
          if i = b.swap then 1 else 0 := by
      simp [Reflection.scalarMatrix, standardR_one_apply]
    simp [Matrix.mul_apply, hr, mul_ite]
  ext a b
  rw [hr, hl]
  rfl

/-- At the classical parameter, any matrix over a commutative coefficient
algebra satisfies the reflection equation. -/
theorem standardReflection_one {B : Type*} [CommRing B] [Algebra K B]
    [Fintype ι] [LinearOrder ι] (L : Matrix ι ι B) :
    Reflection.Satisfies (standardR (1 : K)) L := by
  unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight
  rw [mul_assoc (Reflection.firstLeg L), mul_assoc (Reflection.firstLeg L),
    conjugate_firstLeg_standardR_one]
  change Trace.liftSecond L * Trace.liftFirst L = Trace.liftFirst L * Trace.liftSecond L
  rw [← RTT.pairMatrix_eq_liftFirst_mul_liftSecond]
  ext a b
  rw [RTT.liftSecond_mul_liftFirst_apply, RTT.pairMatrix]
  apply mul_comm

section Classical

variable [CharZero K] {B : Type*} [CommRing B] [Algebra K B]

private theorem one_add_inv_ne_zero : (1 : K) + 1⁻¹ ≠ 0 := by norm_num

private theorem standardWeight_one_ne_zero (k : ℕ) (hk : 0 < k) :
    newtonWeight (1 : K) k ≠ 0 := by
  simpa using (Nat.cast_ne_zero.mpr hk.ne' : (k : K) ≠ 0)

open scoped BigOperators

/-- Specialization of (2.11) to ordinary trace powers at the classical parameter. -/
theorem standardNewton_one (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n + 1) :
    let σ := standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L)
    (i : K) • σ i +
      (∑ j ∈ Finset.range i, ((-1 : K) ^ (i - j)) • (Matrix.trace (L ^ (i - j)) * σ j)) =
        0 := by
  have h := standardMatrixQuantumNewton1995 (K := K) one_ne_zero n L (standardReflection_one L)
    one_add_inv_ne_zero (fun k hk _ => standardWeight_one_ne_zero k hk) hi hin
  rw [quantumNewton_iff_leading_minor] at h
  simpa only [newtonWeight_at_one, standardPowerSum1995_one] using h

/-- The characteristic identity at the classical parameter for arbitrary
matrices over a commutative coefficient algebra. -/
theorem standardCayleyHamilton_one (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) :
    let σ := standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L)
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) = 0 :=
  standardCayleyHamilton1995 (K := K) one_ne_zero n L (standardReflection_one L)
    one_add_inv_ne_zero (fun k hk _ => standardWeight_one_ne_zero k hk)

open Matrix
open scoped Polynomial

private theorem signedMinor_mul_pow (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) :
    let σ := standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L)
    ∑ i ∈ Finset.range (n + 2), (((-1 : B) ^ i * σ (n + 1 - i)) • L ^ i) = 0 := by
  dsimp only
  refine (Finset.sum_congr rfl ?_).trans (standardCayleyHamilton_one (K := K) n L)
  intro i _
  rw [← smul_smul, ← neg_one_smul B L, smul_pow]
  ext a b
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm, mul_assoc]

private theorem signedCharpoly_mul_pow (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) :
    ∑ i ∈ Finset.range (n + 2), (((-1 : B) ^ (n + 1) * L.charpoly.coeff i) • L ^ i) = 0 := by
  nontriviality B
  have hp := L.charpoly.as_sum_range_C_mul_X_pow' (by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega : L.charpoly.natDegree < n + 2)
  have he := (congrArg (Polynomial.aeval L) hp).symm.trans
    (Matrix.aeval_self_charpoly L)
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    ← Algebra.smul_def] at he
  simpa only [Finset.smul_sum, smul_smul, smul_zero] using
    congrArg (fun N : Matrix (Fin (n + 1)) (Fin (n + 1)) B => ((-1 : B) ^ (n + 1)) • N) he

private theorem standardMinor_one_of_cyclic (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B)
    [IsDomain B] (v : Fin (n + 1) → B)
    (hdet : Matrix.det (Matrix.of (fun i (j : Fin (n + 1)) => (L ^ j.val *ᵥ v) i)) ≠ 0)
    (j : ℕ) (hj : j ≤ n + 1) :
    standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L) j =
      (-1 : B) ^ j * L.charpoly.coeff (n + 1 - j) := by
  let σ := standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L)
  let a := fun i : ℕ => (-1 : B) ^ i * σ (n + 1 - i) - (-1) ^ (n + 1) * L.charpoly.coeff i
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) B := Matrix.of (fun i j => (L ^ j.val *ᵥ v) i)
  have hlast : a (n + 1) = 0 := by
    have hc : L.charpoly.coeff (n + 1) = 1 := by
      simpa only [L.charpoly_natDegree_eq_dim, Fintype.card_fin] using L.charpoly_monic.coeff_natDegree
    simp [a, σ, standardMinor1995, hc]
  have hs : ∑ i ∈ Finset.range (n + 2), a i • L ^ i = 0 := by
    simp only [a, sub_smul, Finset.sum_sub_distrib]
    exact (sub_eq_zero.mpr ((signedMinor_mul_pow (K := K) n L).trans (signedCharpoly_mul_pow n L).symm))
  rw [Finset.sum_range_succ, hlast, zero_smul, add_zero, ← Fin.sum_univ_eq_sum_range] at hs
  have hv : M *ᵥ (fun i : Fin (n + 1) => a i) = 0 := by
    have h := congrArg (fun N : Matrix (Fin (n + 1)) (Fin (n + 1)) B => N *ᵥ v) hs
    rw [Matrix.sum_mulVec, Matrix.zero_mulVec] at h
    simp only [Matrix.smul_mulVec] at h
    ext i
    have hi := congrFun h i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Pi.zero_apply, M, mul_comm (a _)] using hi
  have hdetvec : M.det • (fun i : Fin (n + 1) => a i) = 0 := by
    have h := congrArg (fun x => M.adjugate *ᵥ x) hv
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
  have hzero (i : ℕ) (hi : i ≤ n + 1) : a i = 0 := by
    rcases hi.eq_or_lt with rfl | hi
    · exact hlast
    · exact (mul_eq_zero.mp (congrFun hdetvec (⟨i, hi⟩ : Fin (n + 1)))).resolve_left hdet
  have h := sub_eq_zero.mp (hzero (n + 1 - j) (Nat.sub_le ..))
  have hsign (i : ℕ) : (-1 : B) ^ i * (-1) ^ i = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  rw [tsub_tsub_cancel_of_le hj] at h
  have hh := congrArg (fun x => (-1 : B) ^ (n + 1 - j) * x) h
  rw [← mul_assoc, hsign, one_mul, ← mul_assoc, ← pow_add, show n + 1 - j + (n + 1) =
    (n + 1 - j) + (n + 1 - j) + j by omega, pow_add, pow_add, hsign, one_mul] at hh
  exact hh

/-- At the classical parameter the standard contractions are exactly the
signed coefficients of the ordinary characteristic polynomial. -/
theorem standardMinor_one_eq_charpoly_coeff (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) (j : ℕ) (hj : j ≤ n + 1) :
    standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L) j =
      (-1 : B) ^ j * L.charpoly.coeff (n + 1 - j) := by
  let I := Fin (n + 1)
  let T := MvPolynomial (I × I) K
  let G : Matrix I I T := Matrix.of fun i j => MvPolynomial.X (i, j)
  let M : Matrix I I T := Matrix.of fun i j => (G ^ j.val *ᵥ (fun _ => 1)) i
  let d : I → K := fun i => i.val
  let f : T →ₐ[K] K := MvPolynomial.aeval fun ij => Matrix.diagonal d ij.1 ij.2
  have hf : G.map f = Matrix.diagonal d := by
    ext i j
    exact MvPolynomial.aeval_X (fun ij : I × I => Matrix.diagonal d ij.1 ij.2) (i, j)
  have hM : M.map f = Matrix.vandermonde d := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.vandermonde]
    change f.toRingHom ((G ^ j.val *ᵥ (fun _ => 1)) i) = _
    rw [RingHom.map_mulVec]
    change ((G ^ j.val).map f *ᵥ (f ∘ (fun _ => 1))) i = _
    rw [← AlgHom.mapMatrix_apply, map_pow, AlgHom.mapMatrix_apply, hf, Matrix.diagonal_pow]
    simp [Matrix.mulVec_diagonal]
  have hd : Matrix.det M ≠ 0 := by
    intro h
    have h' := (Matrix.det_vandermonde_ne_zero_iff.mpr
      (show Function.Injective d from fun i j hij => Fin.ext (Nat.cast_injective hij)))
    apply h'
    rw [← hM, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, h, map_zero]
  have hg := standardMinor_one_of_cyclic (K := K) n G (fun _ => 1) hd j hj
  let g : T →ₐ[K] B := MvPolynomial.aeval fun ij => L ij.1 ij.2
  have hgL : G.map g = L := by
    ext i j
    exact MvPolynomial.aeval_X (fun ij : I × I => L ij.1 ij.2) (i, j)
  have h := congrArg g hg
  rw [standardMinor1995_map_hom, hgL, map_mul, map_pow, map_neg, map_one] at h
  have hm := congrArg (fun p : B[X] => p.coeff (n + 1 - j)) (G.charpoly_map g.toRingHom)
  rw [Polynomial.coeff_map] at hm
  change (G.map g).charpoly.coeff (n + 1 - j) = g (G.charpoly.coeff (n + 1 - j)) at hm
  rw [hgL] at hm
  rwa [← hm] at h

/-- The sign convention of (2.16) gives the determinant of the negative
charmatrix at the classical parameter. -/
theorem standardCharacteristicPolynomial_one (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) :
    let σ := standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n L)
    signedCharacteristicPolynomial (n + 1) σ =
      Polynomial.C ((-1 : B) ^ (n + 1)) * L.charpoly := by
  nontriviality B
  dsimp only
  rw [signedCharacteristicPolynomial]
  have hdegree : L.charpoly.natDegree < n + 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  conv_rhs => rw [L.charpoly.as_sum_range_C_mul_X_pow' hdegree]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n + 1 := by simpa [Nat.lt_succ_iff] using (Finset.mem_range.mp hi)
  rw [standardMinor_one_eq_charpoly_coeff n L _ (Nat.sub_le ..), tsub_tsub_cancel_of_le hi']
  rw [show -(Polynomial.X : B[X]) = Polynomial.C (-1) * Polynomial.X by simp,
    mul_pow, ← map_pow, map_mul]
  calc
    _ = (Polynomial.C ((-1 : B) ^ i) * Polynomial.C ((-1 : B) ^ (n + 1 - i))) *
        (Polynomial.C (L.charpoly.coeff i) * Polynomial.X ^ i) := by ring
    _ = _ := by rw [← map_mul, ← pow_add, Nat.add_sub_of_le hi']

/-- The standard quantum determinant recovers the ordinary determinant at
the classical parameter. -/
theorem standardDeterminant1995_one (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) :
    standardDeterminant1995 (1 : K) n L = L.det := by
  rw [standardDeterminant1995, one_zpow, map_one, one_mul, standardMinor_one_eq_charpoly_coeff n L _ le_rfl,
    Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
    Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_mul]

/-- The ordinary coefficients are also the specialization of the common
projector-defined coefficients in the generic even-rank construction. -/
theorem canonicalMatrixMinor_standard_one_eq_charpoly_coeff (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B) (j : ℕ) (hj : j ≤ n + 1) :
    canonicalMatrixMinor (1 : K) (n + 1) (genericMatrixWord (standardR (1 : K)) n L)
      (tensorTopProjector (standardR (1 : K)) (1 : K) n) j =
        (-1 : B) ^ j * L.charpoly.coeff (n + 1 - j) := by
  have hn (k : ℕ) (_ : k < n + 1) : qInteger (1 : K) (k + 1) ≠ 0 := by
    simpa [qInteger] using (standardWeight_one_ne_zero (K := K) (k + 1) (by omega))
  rw [canonicalMatrixMinor_standard_eq 1 one_ne_zero n L one_add_inv_ne_zero hn]
  exact standardMinor_one_eq_charpoly_coeff n L j hj

end Classical

end QuantumCharacteristicIdentities
