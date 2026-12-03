module

public import QuantumCharacteristicIdentities.IndependenceReflectionBaseChange
public import QuantumCharacteristicIdentities.StandardLaurentSpecialization
public import QuantumCharacteristicIdentities.GenericParameter
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Scalar extension to the generic Laurent parameter -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The field of fractions of the Laurent coefficient ring. -/
abbrev StandardGenericField (K : Type*) [Field K] := FractionRing K[T;T⁻¹]

/-- The generic parameter, as a unit of the rational function field. -/
def standardGenericParameter (K : Type*) [Field K] : (StandardGenericField K)ˣ :=
  Units.map (algebraMap K[T;T⁻¹] (StandardGenericField K))
    (LaurentPolynomial.isUnit_T (R := K) 1).unit

@[simp] theorem standardGenericParameter_val :
    (standardGenericParameter K : StandardGenericField K) =
      algebraMap K[T;T⁻¹] (StandardGenericField K) (LaurentPolynomial.T 1) := by
  simp [standardGenericParameter]

/-- Inclusion of constants in the generic field. -/
def standardGenericConstants (K : Type*) [Field K] : K →+* StandardGenericField K :=
  (algebraMap K[T;T⁻¹] (StandardGenericField K)).comp LaurentPolynomial.C

/-- Specialization at the generic parameter is the structural embedding of the
Laurent polynomial ring into its fraction field. -/
theorem standardGeneric_eval :
    LaurentPolynomial.eval₂ (standardGenericConstants K) (standardGenericParameter K) =
      algebraMap K[T;T⁻¹] (StandardGenericField K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial K))
  apply Polynomial.ringHom_ext
  · intro k
    simp [LaurentPolynomial.algebraMap_eq_toLaurent, standardGenericConstants]
  · simp [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]

theorem standardGenericParameter_pow_ne_one (k : ℕ) (hk : 0 < k) :
    (standardGenericParameter K : StandardGenericField K) ^ k ≠ 1 := by
  intro h
  rw [standardGenericParameter_val, ← map_pow, LaurentPolynomial.T_pow, mul_one,
    ← map_one (algebraMap K[T;T⁻¹] (StandardGenericField K))] at h
  have he := IsFractionRing.injective K[T;T⁻¹] (StandardGenericField K) h
  have hc := congrArg (fun p : K[T;T⁻¹] => p.coeff (k : ℤ)) he
  change (LaurentPolynomial.T (k : ℤ) : K[T;T⁻¹]).coeff (k : ℤ) =
    (LaurentPolynomial.T 0 : K[T;T⁻¹]).coeff (k : ℤ) at hc
  rw [LaurentPolynomial.T_apply, ite_eq_left rfl, LaurentPolynomial.T_apply,
    ite_eq_right (show (0 : ℤ) ≠ (k : ℤ) by omega)] at hc
  exact one_ne_zero hc

theorem standardGenericParameter_diag_ne_zero :
    (standardGenericParameter K : StandardGenericField K) +
      (standardGenericParameter K : StandardGenericField K)⁻¹ ≠ 0 := by
  let q := (standardGenericParameter K : StandardGenericField K)
  intro h
  have h' : q * (q + q⁻¹) = q * 0 := congrArg (q * ·) h
  rw [mul_add, mul_inv_cancel₀ (standardGenericParameter K).ne_zero, ← pow_two, mul_zero] at h'
  have hq₂ : q ^ 2 = -1 := eq_neg_iff_add_eq_zero.mpr h'
  apply standardGenericParameter_pow_ne_one (K := K) 4 (by decide)
  change q ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hq₂, neg_sq, one_pow]

theorem standardGenericParameter_newtonWeight_ne_zero (k : ℕ) (hk : 0 < k) :
    newtonWeight (standardGenericParameter K : StandardGenericField K) k ≠ 0 :=
  newtonWeight_ne_zero_of_not_root_of_unity _ (standardGenericParameter K).ne_zero
    standardGenericParameter_pow_ne_one hk

theorem standardLaurentBraid_map_generic {I : Type*} [LinearOrder I] :
    (standardLaurentBraid (K := K) (I := I)).map (algebraMap K[T;T⁻¹] (StandardGenericField K)) =
      standardR (standardGenericParameter K : StandardGenericField K) := by
  rw [← standardGeneric_eval]
  ext a b
  simp only [standardLaurentBraid, Matrix.map_apply, Matrix.of_apply, standardR_apply]
  rw [show b.swap = (b.2, b.1) from rfl]
  split_ifs <;> simp [Units.val_inv_eq_inv_val]

namespace Reflection

/-- Relabel the defining braid along equality. -/
def braidCongr {I F : Type*} [Fintype I] [DecidableEq I] [CommRing F]
    {R R' : Matrix (I × I) (I × I) F} (h : R = R') :
    Algebra R ≃ₐ[F] Algebra R' := by
  subst R'
  exact AlgEquiv.refl

@[simp] theorem braidCongr_generators {I F : Type*} [Fintype I] [DecidableEq I] [CommRing F]
    {R R' : Matrix (I × I) (I × I) F} (h : R = R') (i j : I) :
    braidCongr h (generators R i j) = generators R' i j := by
  subst R'
  rfl

end Reflection

/-- The standard reflection algebra over the Laurent polynomial ring maps to
the standard reflection algebra over its fraction field at the generic parameter. -/
def standardLaurentGenericMap {I : Type*} [Fintype I] [LinearOrder I] :
    Reflection.Algebra (standardLaurentBraid (K := K) (I := I)) →+*
      Reflection.Algebra (standardR (ι := I) (standardGenericParameter K : StandardGenericField K)) :=
  (Reflection.braidCongr standardLaurentBraid_map_generic).toRingHom.comp
    (Reflection.baseChangeMap (S := StandardGenericField K) standardLaurentBraid)

@[simp] theorem standardLaurentGenericMap_generators {I : Type*} [Fintype I] [LinearOrder I]
    (i j : I) :
    standardLaurentGenericMap (Reflection.generators (standardLaurentBraid (K := K)) i j) =
      Reflection.generators (standardR (standardGenericParameter K : StandardGenericField K)) i j := by
  change Reflection.braidCongr standardLaurentBraid_map_generic
    (Reflection.baseChangeMap standardLaurentBraid (Reflection.generators standardLaurentBraid i j)) = _
  rw [Reflection.baseChangeMap_generators, Reflection.braidCongr_generators]

@[simp] theorem standardLaurentGenericMap_scalar {I : Type*} [Fintype I] [LinearOrder I]
    (f : K[T;T⁻¹]) :
    standardLaurentGenericMap
      (algebraMap K[T;T⁻¹] (Reflection.Algebra (standardLaurentBraid (K := K) (I := I))) f) =
      algebraMap (StandardGenericField K) _
        (LaurentPolynomial.eval₂ (standardGenericConstants K) (standardGenericParameter K) f) := by
  change Reflection.braidCongr standardLaurentBraid_map_generic
    (Reflection.baseChangeMap standardLaurentBraid (algebraMap K[T;T⁻¹] _ f)) = _
  rw [Reflection.baseChangeMap_scalar, AlgEquiv.commutes, standardGeneric_eval]

/-- Left regularity over the Laurent ring persists at the generic parameter. -/
theorem standardLaurentGenericMap_mul_injective {I : Type*} [Fintype I] [LinearOrder I]
    (a : Reflection.Algebra (standardLaurentBraid (K := K) (I := I)))
    (ha : Function.Injective (a * ·)) :
    Function.Injective (standardLaurentGenericMap a * ·) := by
  let := IsLocalization.flat (StandardGenericField K) (nonZeroDivisors K[T;T⁻¹])
  have hi := Reflection.baseChangeMap_mul_injective (S := StandardGenericField K)
    standardLaurentBraid a ha
  let e := Reflection.braidCongr (standardLaurentBraid_map_generic (K := K) (I := I))
  intro x y h
  apply e.symm.injective
  apply hi
  have he : e.symm (standardLaurentGenericMap a) = Reflection.baseChangeMap standardLaurentBraid a := by
    change e.symm (e (Reflection.baseChangeMap standardLaurentBraid a)) = _
    exact e.symm_apply_apply _
  simpa only [map_mul, he] using congrArg e.symm h

end

end QuantumCharacteristicIdentities
