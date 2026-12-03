module

public import QuantumCharacteristicIdentities.IndependenceLaurentBaseChange
public import QuantumCharacteristicIdentities.StandardCenterIndependence
public import QuantumCharacteristicIdentities.StandardDeterminantAdic
public import QuantumCharacteristicIdentities.StandardPBWMonodromyBasis

/-! # Generic independence from freeness of the Laurent reflection algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Over the fraction field of the Laurent polynomial ring, regularity
of the quantum determinant follows from freeness of the integral algebra. -/
theorem standardGenericDeterminant_regular_of_laurent_free (n : ℕ)
    [Module.Free K[T;T⁻¹] (LaurentReflection K n)] :
    Function.Injective
      (GeneralLinear.determinant (standardGenericParameter K : StandardGenericField K) n * ·) := by
  let q := standardGenericParameter K
  let f := standardLaurentGenericMap (K := K) (I := Fin (n + 1))
  have hmap := standardLaurentDeterminant_map_of_eval (standardGenericConstants K) q n f
    (standardLaurentGenericMap_generators (K := K)) (standardLaurentGenericMap_scalar (K := K))
    (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk)
  have hreg := standardLaurentGenericMap_mul_injective (standardLaurentDeterminant K n)
    (standardLaurentDeterminant_regular_of_free n)
  intro x y hxy
  apply hreg
  change f (standardLaurentDeterminant K n) * x = f (standardLaurentDeterminant K n) * y
  rw [hmap, smul_mul_assoc, smul_mul_assoc]
  exact congrArg (_ • ·) hxy

/-- The full family of characteristic minors is independent over the
generic field if the integral standard reflection algebras are free
over the Laurent ring. -/
theorem standardGenericMinorParameters_injective_of_laurent_free (n : ℕ)
    (hfree : ∀ m, 0 < m → m ≤ n → Module.Free K[T;T⁻¹] (LaurentReflection K m)) :
    Function.Injective (standardMinorParameters (standardGenericParameter K).ne_zero n
      standardGenericParameter_diag_ne_zero
      (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk)) := by
  apply standardMinorParameters_injective_of_determinant_regular
  intro m hm hmn
  let := hfree m hm hmn
  exact standardGenericDeterminant_regular_of_laurent_free m

/-- Absence of torsion at the classical parameter in the integral
standard algebras suffices for all-minor independence at generic `q`. -/
theorem standardGenericMinorParameters_injective_of_no_parameter_torsion (n : ℕ)
    (hreg : ∀ m, 0 < m → m ≤ n → ∀ x : LaurentReflection K m,
      laurentParameterDifference (1 : Kˣ) • x = 0 → x = 0) :
    Function.Injective (standardMinorParameters (standardGenericParameter K).ne_zero n
      standardGenericParameter_diag_ne_zero
      (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk)) :=
  standardGenericMinorParameters_injective_of_laurent_free n
    (fun m hm hmn => StandardPBW.laurent_free_iff_no_parameter_torsion.mpr (hreg m hm hmn))

/-- The quantum determinant is regular at the generic parameter in every standard rank. -/
theorem standardGenericDeterminant_regular (n : ℕ) :
    Function.Injective
      (GeneralLinear.determinant (standardGenericParameter K : StandardGenericField K) n * ·) :=
  standardGenericDeterminant_regular_of_laurent_free n

/-- The entire family of standard characteristic minors is algebraically
independent over the rational function field in the parameter. -/
theorem standardGenericMinorParameters_injective (n : ℕ) :
    Function.Injective (standardMinorParameters (standardGenericParameter K).ne_zero n
      standardGenericParameter_diag_ne_zero
      (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk)) :=
  standardGenericMinorParameters_injective_of_laurent_free n (fun _ _ _ => inferInstance)

end QuantumCharacteristicIdentities
