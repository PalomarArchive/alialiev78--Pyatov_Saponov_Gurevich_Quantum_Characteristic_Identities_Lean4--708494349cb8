module

public import QuantumCharacteristicIdentities.CayleyHamilton
public import QuantumCharacteristicIdentities.CharacteristicExpansion
public import QuantumCharacteristicIdentities.ShiftedCaps
public import Mathlib.Algebra.Polynomial.Coeff

/-! # The characteristic word and the matrix adjugate

The rank-one sign projector turns the scalar evaluation of the characteristic
word into its action on an alternating column. An extra tensor leg allows
contraction with the shifted alternating covector. Invertibility of the
overlap then gives the adjugate equation.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Polynomial
open scoped Polynomial BigOperators

variable {K A I D : Type*} [Field K] [Ring A] [Algebra K A]
  [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Scalars act through constant polynomials, also for noncommutative coefficients. -/
noncomputable scoped instance polynomialAlgebra : Algebra K A[X] where
  algebraMap := C.comp (algebraMap K A)
  toSMul := inferInstance
  commutes' k P := by
    ext j
    simpa only [RingHom.comp_apply, coeff_C_mul, coeff_mul_C] using
      Algebra.commutes k (P.coeff j)
  smul_def' k P := by
    ext j
    simpa only [RingHom.comp_apply, coeff_smul, coeff_C_mul] using Algebra.smul_def k (P.coeff j)

/-- A central formal indeterminate in the tensor matrix algebra. -/
noncomputable def matrixIndeterminate : Subring.center (Matrix D D A[X]) :=
  ⟨Matrix.scalar D X, Subring.mem_center_iff.mpr fun P =>
    (Matrix.scalar_commute X commute_X P).eq.symm⟩

set_option maxHeartbeats 1000000 in
/-- The compressed word expansion gives the characteristic polynomial
once the smaller contracted powers are identified with constant coefficients. -/
theorem characteristicWord_scalar_contraction {n : ℕ} (q : K) (hq : q ≠ 0)
    (s : Hecke.System K (Matrix D D A[X]) (q ^ 2) n) (L₁ : Matrix D D A[X])
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L₁)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0)
    (U : Matrix D Unit A[X]) (V : Matrix Unit D A[X]) (hVU : V * U = 1)
    (hUV : U * V = Hecke.antisymmetrizer s.T (q ^ 2) (n + 1)) (σ : ℕ → A)
    (hσ : ∀ j ≤ n + 1, minorNormalization q (n + 1) j •
      (V * (L₁ * Hecke.chain (s.originalGenerator q) 0 (j - 1)) ^ j * U) =
        Matrix.scalar Unit (C (σ j))) :
    V * paperCharacteristicWord q s L₁ matrixIndeterminate * U =
      Matrix.scalar Unit (signedCharacteristicPolynomial (n + 1) σ) := by
  let P : Matrix D D A[X] := U * V
  have hn (k : ℕ) (hk : k < n + 1) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [show Hecke.geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k
      from (qInteger_succ_mul_pow q hq k).symm, qInteger]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hw _ (by omega) (by omega)))
      (pow_ne_zero _ hq)
  have hleft (i : ℕ) (hi : i < n) : P * s.T i = P := by
    change (U * V) * s.T i = U * V
    rw [hUV]
    exact s.right_eigen le_rfl hn (by omega)
  have hright (i : ℕ) (hi : i < n) : s.T i * P = P := by
    change s.T i * (U * V) = U * V
    rw [hUV]
    exact s.left_eigen le_rfl (by omega)
  have hVP : V * P = V := by simp only [P, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have hPU : P * U = U := by simp only [P, Matrix.mul_assoc, hVU, Matrix.mul_one]
  have sandwich (Y : Matrix D D A[X]) : V * (P * Y * P) * U = V * Y * U := by
    rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hVP, Matrix.mul_assoc (V * Y), hPU]
  have h := paperCharacteristicWord_compressed_expansion q hq s matrixIndeterminate hL hw hleft hright
  have hh := congrArg (fun M : Matrix D D A[X] => V * M * U) h
  simp only [sandwich, Matrix.mul_sum, Matrix.sum_mul] at hh
  rw [hh, signedCharacteristicPolynomial, map_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hji : n + 2 - 1 - j = n + 1 - j := by omega
  have hv : n + 1 - (n + 2 - 1 - j) = j := by omega
  rw [hji] at hv
  rw [hji, hv, map_mul]
  have hscalar : (-((matrixIndeterminate (D := D) (A := A)).val)) ^ j =
      Matrix.scalar D ((-X) ^ j : A[X]) := by
    change (-(Matrix.scalar D X)) ^ j = _
    rw [map_pow, map_neg]
  let Y := (L₁ * Hecke.chain (s.originalGenerator q) 0 (n + 1 - j - 1)) ^ (n + 1 - j)
  let c := minorNormalization q (n + 1) (n + 1 - j)
  have hmove : V * Matrix.scalar D ((-X) ^ j) = Matrix.scalar Unit ((-X) ^ j) * V :=
    (Matrix.scalar_comm _ (fun a : A[X] => (commute_X a).neg_left.pow_left j) V).symm
  rw [hscalar]
  change V * (Matrix.scalar D ((-X) ^ j) * (c • (P * Y * P))) * U = _
  calc
    _ = Matrix.scalar Unit ((-X) ^ j) * (V * (c • (P * Y * P)) * U) := by
      rw [← Matrix.mul_assoc V, hmove]
      simp only [Matrix.mul_assoc]
    _ = _ := congrArg (Matrix.scalar Unit ((-X) ^ j) * ·) <| calc
      V * (c • (P * Y * P)) * U = (c • (V * (P * Y * P))) * U :=
        congrArg (· * U) (Matrix.mul_smul V c (P * Y * P))
      _ = c • (V * (P * Y * P) * U) := Matrix.smul_mul c _ U
      _ = _ := by rw [sandwich]; exact hσ (n + 1 - j) (by omega)

/-- The characteristic word acts by its contracted coefficient on the normalized
top column. -/
theorem characteristicWord_mul_topColumn {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n)
    (L₁ : Matrix D D A) (x : Subring.center (Matrix D D A))
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L₁)
    (hre : s.T 0 * L₁ * s.T 0 * L₁ = L₁ * s.T 0 * L₁ * s.T 0)
    (hn : ∀ k < n + 1, Hecke.geometric (q ^ 2) (k + 1) ≠ 0)
    (U : Matrix D Unit A) (V : Matrix Unit D A) (hVU : V * U = 1)
    (hUV : U * V = Hecke.antisymmetrizer s.T (q ^ 2) (n + 1))
    (Δ : A) (hcoeff : V * paperCharacteristicWord q s L₁ x * U = Matrix.scalar Unit Δ) :
    paperCharacteristicWord q s L₁ x * U = U * Matrix.scalar Unit Δ := by
  let W := paperCharacteristicWord q s L₁ x
  have hP : (U * V) * (W * (U * V)) = W * (U * V) := by
    rw [hUV]
    exact paperCharacteristicWord_sign_projection q s x hL hre hn
      (fun i hi => s.left_eigen le_rfl (by omega))
  have hU : (U * V) * U = U := by rw [Matrix.mul_assoc, hVU, Matrix.mul_one]
  have hWU : (U * V) * (W * U) = W * U := by
    have he := congrArg (fun M : Matrix D D A => M * U) hP
    change ((U * V) * (W * (U * V))) * U = (W * (U * V)) * U at he
    simpa only [Matrix.mul_assoc, hVU, Matrix.mul_one] using he
  calc
    W * U = (U * V) * (W * U) := hWU.symm
    _ = U * (V * W * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcoeff]

/-- Place the top column in the first tensor slots and leave the final slot free. -/
def appendTopColumn (U : Matrix D Unit A) : Matrix (D × I) I A :=
  fun a i => if a.2 = i then U a.1 () else 0

omit [DecidableEq D] in
theorem liftFirst_mul_appendTopColumn (W : Matrix D D A) (U : Matrix D Unit A) :
    Trace.liftFirst W * appendTopColumn U = appendTopColumn (W * U) (I := I) := by
  ext ⟨a, i⟩ j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Trace.liftFirst, appendTopColumn, ite_mul, mul_ite]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, Trace.liftFirst, appendTopColumn, ite_mul,
      mul_ite, h]

omit [Fintype D] [DecidableEq D] in
theorem appendTopColumn_mul_scalar (U : Matrix D Unit A) (δ : A) :
    appendTopColumn U * Matrix.scalar I δ = appendTopColumn (U * Matrix.scalar Unit δ) := by
  ext ⟨a, i⟩ j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply, appendTopColumn, Matrix.diagonal, mul_ite]
  · simp [Matrix.mul_apply, appendTopColumn, Matrix.diagonal, mul_ite, h]

private theorem liftFirst_matrixIndeterminate :
    Trace.liftFirst (matrixIndeterminate (D := D) (A := A) : Matrix D D A[X]) =
      Matrix.scalar (D × I) X := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [Trace.liftFirst, matrixIndeterminate, Matrix.diagonal, h]

omit [Fintype D] [Fintype I] [DecidableEq D] in
private theorem liftFirst_sub (M N : Matrix D D A) :
    Trace.liftFirst (M - N) = (Trace.liftFirst M - Trace.liftFirst N : Matrix (D × I) (D × I) A) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;> simp [Trace.liftFirst, h]

/-- The scalar characteristic polynomial of the full word gives the matrix
identity when the shifted alternating overlap is invertible and scalar over
the coefficients of that polynomial. -/
theorem cayleyHamilton_of_characteristicWord {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A[X]) (q ^ 2) n)
    (L : Matrix I I A) (L₁ : Matrix D D A[X])
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L₁)
    (hre : s.T 0 * L₁ * s.T 0 * L₁ = L₁ * s.T 0 * L₁ * s.T 0)
    (hn : ∀ k < n + 1, Hecke.geometric (q ^ 2) (k + 1) ≠ 0)
    (U : Matrix D Unit A[X]) (V : Matrix Unit D A[X]) (hVU : V * U = 1)
    (hUV : U * V = Hecke.antisymmetrizer s.T (q ^ 2) (n + 1))
    (Vshift : Matrix I (D × I) A[X]) (hV : Vshift * Trace.liftFirst L₁ = L.map C * Vshift)
    (M : (Matrix I I A[X])ˣ)
    (hM : Vshift * appendTopColumn (I := I) U = (M : Matrix I I A[X]))
    (σ : ℕ → A)
    (hcentral : Commute (M : Matrix I I A[X]) (Matrix.scalar I (signedCharacteristicPolynomial (n + 1) σ)))
    (hcoeff : V * paperCharacteristicWord q s L₁ matrixIndeterminate * U =
      Matrix.scalar Unit (signedCharacteristicPolynomial (n + 1) σ)) :
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar I (σ (n + 1 - i))) = 0 := by
  let Δ := signedCharacteristicPolynomial (n + 1) σ
  let B : Matrix (D × I) (D × I) A[X] :=
    Trace.liftFirst (paperCharacteristicAdjugate q s L₁ matrixIndeterminate)
  let U' : Matrix (D × I) I A[X] := appendTopColumn U
  have he := characteristicWord_mul_topColumn q s L₁ matrixIndeterminate hL hre hn U V hVU hUV Δ hcoeff
  have hword : (Trace.liftFirst L₁ - Matrix.scalar (D × I) X) * B * U' = U' * Matrix.scalar I Δ := by
    dsimp only [B, U']
    rw [← liftFirst_matrixIndeterminate, ← liftFirst_sub, ← Trace.liftFirst_mul,
      ← paperCharacteristicWord_eq_shift_mul_adjugate, liftFirst_mul_appendTopColumn, he,
      appendTopColumn_mul_scalar]
  have hx : Vshift * Matrix.scalar (D × I) X = Matrix.scalar I X * Vshift :=
    (Matrix.scalar_comm X commute_X Vshift).symm
  have hAdj : (L.map C - Matrix.scalar I X) * (Vshift * (B * U')) =
      (M : Matrix I I A[X]) * Matrix.scalar I Δ := by
    calc
      _ = Vshift * ((Trace.liftFirst L₁ - Matrix.scalar (D × I) X) * B * U') := by
        rw [← Matrix.mul_assoc (L.map C - Matrix.scalar I X), Matrix.sub_mul, ← hV,
          ← hx, ← Matrix.mul_sub]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hword, ← Matrix.mul_assoc, show Vshift * U' = _ from hM]
  apply cayleyHamilton_of_matrix_adjugate L (n + 1) σ
    ((Vshift * (B * U')) * ((M⁻¹ : (Matrix I I A[X])ˣ) : Matrix I I A[X]))
  rw [← Matrix.mul_assoc, hAdj, hcentral.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- For the two tensor cap placements, the intertwining and commuting
properties follow directly from their entries over the scalar field. -/
theorem cayleyHamilton_of_shiftedCaps {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (q : K) (s : Hecke.System K (Matrix (I × J) (I × J) A[X]) (q ^ 2) n)
    (L : Matrix I I A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) (Trace.liftFirst (L.map C)))
    (hre : let M : Matrix (I × J) (I × J) A[X] := Trace.liftFirst (L.map C)
      s.T 0 * M * s.T 0 * M = M * s.T 0 * M * s.T 0)
    (hn : ∀ k < n + 1, Hecke.geometric (q ^ 2) (k + 1) ≠ 0)
    (u v : I × J → K) (hvu : ∑ t, v t * u t = 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) A[X]) =
      Hecke.antisymmetrizer s.T (q ^ 2) (n + 1))
    (vshift : J × I → K)
    (hoverlap : IsUnit (Trace.shiftedRow vshift * Trace.unshiftedColumn u : Matrix I I K))
    (σ : ℕ → A)
    (hcoeff : Trace.scalarRow v * paperCharacteristicWord q s (Trace.liftFirst (L.map C))
      matrixIndeterminate * Trace.scalarColumn u =
        Matrix.scalar Unit (signedCharacteristicPolynomial (n + 1) σ)) :
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar I (σ (n + 1 - i))) = 0 := by
  obtain ⟨M, hM⟩ := Trace.shiftedRow_mul_unshiftedColumn_isUnit (A := A[X]) vshift u hoverlap
  refine cayleyHamilton_of_characteristicWord q s L (Trace.liftFirst (L.map C)) hL hre hn
    (Trace.scalarColumn u) (Trace.scalarRow v) (Trace.scalar_row_column_eq_one _ _ hvu) hP
    (Trace.shiftedRow vshift) (Trace.shiftedRow_liftFirst _ _) M hM.symm σ ?_ hcoeff
  rw [hM]
  exact Trace.shiftedRow_mul_unshiftedColumn_commute_scalar _ _ _

end QuantumCharacteristicIdentities
