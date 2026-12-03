module

public import QuantumCharacteristicIdentities.StandardLaurentSpecialization
public import QuantumCharacteristicIdentities.StandardGenericComparison
public import QuantumCharacteristicIdentities.GeneralLinear
public import QuantumCharacteristicIdentities.ClassicalReflection

/-! # Integral contractions for the standard characteristic coefficients -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open BraidWord Matrix
open scoped LaurentPolynomial

variable {K : Type*} [Field K]

private theorem tensorHeadLift_map_coeff {C D I : Type*} [CommRing C] [CommRing D]
    [Fintype I] [DecidableEq I] (f : C →+* D) (n : ℕ)
    (M : Matrix (Fin n → I) (Fin n → I) C) :
    (tensorHeadLift n M).map f = tensorHeadLift n (M.map f) := by
  ext u v
  rcases (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective u with ⟨⟨a, x⟩, rfl⟩
  rcases (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective v with ⟨⟨b, y⟩, rfl⟩
  change f (tensorHeadLift n M (Fin.cons a x) (Fin.cons b y)) =
    tensorHeadLift n (M.map f) (Fin.cons a x) (Fin.cons b y)
  simp only [tensorHeadLift_apply, map_mul, Matrix.map_apply, Matrix.one_apply, apply_ite,
    map_zero, map_one]

/-- Adjacent tensor placements commute with scalar change. -/
theorem tensorAdjacent_map_coeff {C D I : Type*} [CommRing C] [CommRing D]
    [Fintype I] [DecidableEq I] (f : C →+* D)
    (R : Matrix (I × I) (I × I) C) (n i : ℕ) :
    (tensorAdjacent R n i).map f = tensorAdjacent (R.map f) n i := by
  induction n generalizing i with
  | zero => simp [tensorAdjacent]
  | succ n ih =>
    cases n with
    | zero => simp [tensorAdjacent]
    | succ n =>
      cases i with
      | zero =>
        ext a b
        by_cases h : Fin.tail (Fin.tail a) = Fin.tail (Fin.tail b) <;>
          simp [tensorAdjacent, tensorFirstPair, Matrix.one_apply, h]
      | succ i =>
        simp only [tensorAdjacent, tensorHeadLift_map_coeff, ih]

/-- The universal standard reflection algebra over Laurent polynomials. -/
abbrev LaurentReflection (K : Type*) [Field K] (n : ℕ) :=
  Reflection.Algebra (standardLaurentBraid (K := K) (I := Fin (n + 1)))

/-- The standard tensor word before evaluation of the Laurent parameter. -/
noncomputable def standardLaurentWord (K : Type*) [Field K] (n : ℕ) :
    ℕ → Matrix (StandardTensor n) (StandardTensor n) (LaurentReflection K n) :=
  let R := standardLaurentBraid (K := K) (I := Fin (n + 1))
  genericMatrixWord R n (Reflection.generators R)

variable {F : Type*} [Field F]

/-- Evaluation of the Laurent braid over a possibly larger field. -/
theorem laurentBraid_map_eval {I : Type*} [LinearOrder I] (c : K →+* F) (q : Fˣ) :
    (standardLaurentBraid (K := K) (I := I)).map (LaurentPolynomial.eval₂ c q) =
      standardR (q : F) := by
  ext a b
  simp only [standardLaurentBraid, Matrix.map_apply, Matrix.of_apply, standardR_apply]
  rw [show b.swap = (b.2, b.1) from rfl]
  split_ifs <;> simp [Units.val_inv_eq_inv_val]

private theorem laurentWord_map (c : K →+* F) (q : Fˣ) (n : ℕ)
    (f : LaurentReflection K n →+* GeneralLinear.Base (q : F) n)
    (hgen : ∀ i j : Fin (n + 1),
      f (Reflection.generators standardLaurentBraid i j) = Reflection.generators (standardR (q : F)) i j)
    (hscalar : ∀ k : K[T;T⁻¹], f (algebraMap K[T;T⁻¹] _ k) = algebraMap F _ (LaurentPolynomial.eval₂ c q k))
    (i : ℕ) :
    (standardLaurentWord K n i).map f =
      standardMatrixWord (q : F) n (Reflection.generators (standardR (q : F))) i := by
  rw [← genericMatrixWord_standard]
  cases i with
  | zero =>
    ext a b
    by_cases h : a.2 = b.2 <;>
      simp [standardLaurentWord, Trace.liftFirst, h, hgen]
  | succ i =>
    ext a b
    simp only [standardLaurentWord, Matrix.map_apply, genericMatrixWord_succ,
      genericTensorMatrixHom_apply, hscalar]
    congr 1
    have h := (tensorAdjacent_map_coeff (LaurentPolynomial.eval₂ c q)
      (standardLaurentBraid (K := K) (I := Fin (n + 1))) (n + 1) i).trans <| by
      rw [laurentBraid_map_eval]
    exact congrArg (fun M : Matrix (Fin (n + 1) → Fin (n + 1)) _ F =>
      M (Fin.cons a.1 a.2) (Fin.cons b.1 b.2)) h

private theorem ascending_map_coeff {C D U : Type*} [Ring C] [Ring D] [Fintype U]
    [DecidableEq U] (f : C →+* D) (r : ℕ → Matrix U U C) (a k : ℕ) :
    (ascending r a k).map f = ascending (fun i => (r i).map f) a k := by
  induction k generalizing a with
  | zero => simp [ascending]
  | succ k ih => rw [ascending, ascending, Matrix.map_mul, ih]

/-- The standard alternating tensor with Laurent polynomial coordinates. -/
noncomputable def standardLaurentTopColumn (K : Type*) [Field K] (n : ℕ)
    (a : StandardTensor n) : K[T;T⁻¹] :=
  tensorEpsilon (LaurentPolynomial.T 1) (Fin.cons a.1 a.2)

private theorem laurentTopColumn_map (c : K →+* F) (q : Fˣ) (n : ℕ) (a : StandardTensor n) :
    LaurentPolynomial.eval₂ c q (standardLaurentTopColumn K n a) =
      standardTopColumn (q : F) n a := by
  simp only [standardLaurentTopColumn, standardTopColumn, tensorEpsilon, quantumEpsilon]
  split <;> simp [LaurentPolynomial.eval₂_T]

/-- The unnormalized tensor contraction defining the `j`th characteristic
coefficient, constructed directly over the Laurent parameter ring. -/
noncomputable def standardLaurentRawMinor (K : Type*) [Field K] (n j : ℕ) :
    Reflection.Algebra (standardLaurentBraid (K := K) (I := Fin (n + 1))) :=
  matrixContraction (standardLaurentTopColumn K n) (standardLaurentTopColumn K n)
    (ascending (standardLaurentWord K n) 0 j ^ j)

/-- The unnormalized contraction commutes with evaluation in any field. -/
theorem standardLaurentRawMinor_map_of_eval (c : K →+* F) (q : Fˣ) (n j : ℕ)
    (f : LaurentReflection K n →+* GeneralLinear.Base (q : F) n)
    (hgen : ∀ i j : Fin (n + 1),
      f (Reflection.generators standardLaurentBraid i j) = Reflection.generators (standardR (q : F)) i j)
    (hscalar : ∀ k : K[T;T⁻¹], f (algebraMap K[T;T⁻¹] _ k) = algebraMap F _ (LaurentPolynomial.eval₂ c q k)) :
    f (standardLaurentRawMinor K n j) =
      matrixContraction (standardTopColumn (q : F) n) (standardTopColumn (q : F) n)
        (ascending (standardMatrixWord (q : F) n (Reflection.generators (standardR (q : F)))) 0 j ^ j) := by
  let r := standardLaurentWord K n
  let s := standardMatrixWord (q : F) n
    (Reflection.generators (standardR (ι := Fin (n + 1)) (q : F)))
  have hword : (fun i => (r i).map f) = s := funext (laurentWord_map c q n f hgen hscalar)
  have hpow : (ascending r 0 j ^ j).map f = ascending s 0 j ^ j := by
    rw [Matrix.map_pow, ascending_map_coeff, hword]
  have hrow : (Trace.scalarRow (standardLaurentTopColumn K n) : Matrix Unit (StandardTensor n)
      (LaurentReflection K n)).map f = Trace.scalarRow (standardTopColumn (q : F) n) := by
    ext a b
    simp only [Matrix.map_apply, Trace.scalarRow, hscalar, laurentTopColumn_map]
  have hcol : (Trace.scalarColumn (standardLaurentTopColumn K n) : Matrix (StandardTensor n) Unit
      (LaurentReflection K n)).map f = Trace.scalarColumn (standardTopColumn (q : F) n) := by
    ext a b
    simp only [Matrix.map_apply, Trace.scalarColumn, hscalar, laurentTopColumn_map]
  change (Trace.scalarRow (standardLaurentTopColumn K n) * (ascending r 0 j ^ j) *
    Trace.scalarColumn (standardLaurentTopColumn K n) : Matrix Unit Unit (LaurentReflection K n)).map f () () = _
  rw [Matrix.map_mul, Matrix.map_mul, hrow, hpow, hcol]
  rfl

theorem standardLaurentRawMinor_specialize (q : Kˣ) (n j : ℕ) :
    standardLaurentSpecialize q (standardLaurentRawMinor K n j) =
      matrixContraction (standardTopColumn (q : K) n) (standardTopColumn (q : K) n)
        (ascending (standardMatrixWord (q : K) n (Reflection.generators (standardR (q : K)))) 0 j ^ j) :=
  standardLaurentRawMinor_map_of_eval (RingHom.id K) q n j _
    (standardLaurentSpecialize_generators q) (standardLaurentSpecialize_scalar q)

/-- Every positive characteristic coefficient is a scalar multiple of the
specialized Laurent contraction, with the normalization in the 1995 paper. -/
theorem standardLaurentRawMinor_scaled (q : Kˣ) (n j : ℕ) (hj : j ≠ 0) :
    (minorNormalization (q : K) (n + 1) j / tensorEpsilonSquaredNorm (q : K) (n + 1)) •
      standardLaurentSpecialize q (standardLaurentRawMinor K n j) =
        standardMinor1995 (q : K) n
          (standardMatrixWord (q : K) n (Reflection.generators (standardR (q : K)))) j := by
  rw [standardLaurentRawMinor_specialize, standardMinor1995, ite_eq_right hj]

/-- An integral representative of the normalized quantum determinant after
multiplying it by the squared norm of the alternating tensor. -/
noncomputable def standardLaurentDeterminant (K : Type*) [Field K] (n : ℕ) :
    LaurentReflection K n :=
  algebraMap K[T;T⁻¹] _ (LaurentPolynomial.T (-(n : ℤ))) * standardLaurentRawMinor K n (n + 1)

/-- Evaluation sends the integral determinant to the normalized determinant
times the same tensor norm as in the base field. -/
theorem standardLaurentDeterminant_map_of_eval (c : K →+* F) (q : Fˣ) (n : ℕ)
    (f : LaurentReflection K n →+* GeneralLinear.Base (q : F) n)
    (hgen : ∀ i j : Fin (n + 1),
      f (Reflection.generators standardLaurentBraid i j) = Reflection.generators (standardR (q : F)) i j)
    (hscalar : ∀ k : K[T;T⁻¹], f (algebraMap K[T;T⁻¹] _ k) = algebraMap F _ (LaurentPolynomial.eval₂ c q k))
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (q : F) k ≠ 0) :
    f (standardLaurentDeterminant K n) =
      tensorEpsilonSquaredNorm (q : F) (n + 1) • GeneralLinear.determinant (q : F) n := by
  have hn : tensorEpsilonSquaredNorm (q : F) (n + 1) ≠ 0 := by
    apply tensorEpsilonSquaredNorm_ne_zero (q : F) q.ne_zero
    intro i hi
    simpa [qInteger] using mul_ne_zero (pow_ne_zero i q.ne_zero) (hw (i + 1) (by omega) (by omega))
  have htop : minorNormalization (q : F) (n + 1) (n + 1) = 1 := by
    rw [minorNormalization, Nat.sub_self, show weightFactorial (q : F) 0 = 1 by simp [weightFactorial],
      mul_one, div_self (weightFactorial_ne_zero (q : F) hw le_rfl)]
  have hs : (tensorEpsilonSquaredNorm (q : F) (n + 1))⁻¹ • f (standardLaurentRawMinor K n (n + 1)) =
      standardMinor1995 (q : F) n
        (standardMatrixWord (q : F) n (Reflection.generators (standardR (q : F)))) (n + 1) := by
    rw [standardLaurentRawMinor_map_of_eval c q n (n + 1) f hgen hscalar, standardMinor1995,
      ite_eq_right (Nat.succ_ne_zero n), htop, one_div]
  have hs' := congrArg (fun x : GeneralLinear.Base (q : F) n =>
    tensorEpsilonSquaredNorm (q : F) (n + 1) • x) hs
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul] at hs'
  rw [standardLaurentDeterminant, map_mul, hscalar, LaurentPolynomial.eval₂_T,
    Units.val_zpow_eq_zpow_val, hs', mul_smul_comm, GeneralLinear.determinant, standardDeterminant1995]
  rw [show 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ) by omega]

theorem standardLaurentDeterminant_specialize (q : Kˣ) (n : ℕ)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (q : K) k ≠ 0) :
    standardLaurentSpecialize q (standardLaurentDeterminant K n) =
      tensorEpsilonSquaredNorm (q : K) (n + 1) • GeneralLinear.determinant (q : K) n :=
  standardLaurentDeterminant_map_of_eval (RingHom.id K) q n _
    (standardLaurentSpecialize_generators q) (standardLaurentSpecialize_scalar q) hw

/-- At the classical parameter the Laurent determinant specializes to a
nonzero scalar times the determinant of the coordinate matrix. -/
theorem standardLaurentDeterminant_specialize_one [CharZero K] (n : ℕ) :
    classicalReflectionEquiv
        (standardLaurentSpecialize (1 : Kˣ) (standardLaurentDeterminant K n)) =
      tensorEpsilonSquaredNorm (1 : K) (n + 1) •
        (Matrix.of (fun i j : Fin (n + 1) => MvPolynomial.X (i, j) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K))).det := by
  have hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (1 : K) k ≠ 0 := by
    intro k hk _
    simp [hk.ne']
  rw [standardLaurentDeterminant_specialize (1 : Kˣ) n hw, map_smul]
  let e := classicalReflectionEquiv (K := K) (I := Fin (n + 1))
  change _ • e.toAlgHom (standardDeterminant1995 (1 : K) n _) = _
  rw [standardDeterminant1995_map_hom (1 : K) n _ e.toAlgHom,
    standardDeterminant1995_one]
  congr 2
  exact Matrix.ext fun i j => classicalReflectionEquiv_generators i j

end QuantumCharacteristicIdentities
