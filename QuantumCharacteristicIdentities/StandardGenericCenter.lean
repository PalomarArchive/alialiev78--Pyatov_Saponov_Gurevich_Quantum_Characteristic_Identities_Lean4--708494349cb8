module

public import QuantumCharacteristicIdentities.StandardLaurentTraceGrading
public import QuantumCharacteristicIdentities.IndependenceGenericCenter
public import QuantumCharacteristicIdentities.StandardPBWMonodromyBasis
public import QuantumCharacteristicIdentities.StandardPoissonConditionalJacobi

/-! # The center of the standard reflection algebra at a generic parameter -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

local notation "F" => StandardGenericField K
local notation "q₀" => (standardGenericParameter K : F)
local notation "π" => (laurentParameterDifference (1 : Kˣ))

theorem standardGeneric_center_eq_adjoin_minors_of_no_parameter_torsion (n : ℕ)
    (hreg : Function.Injective (fun x : LaurentReflection K n => π • x)) :
    Subalgebra.center F (Reflection.Algebra (standardR (ι := Fin (n + 1)) q₀)) =
      Algebra.adjoin F (degreeValues (universalStandardMinor q₀ n) (n + 1)) := by
  let L := Reflection.generators (standardR (ι := Fin (n + 1)) q₀)
  have hre := Reflection.generators_satisfy (standardR (ι := Fin (n + 1)) q₀)
  have hwt (j : ℕ) (hj : 0 < j) (hjn : j ≤ n + 1) : newtonWeight q₀ j ≠ 0 :=
    standardGenericParameter_newtonWeight_ne_zero j hj
  have hp : Algebra.adjoin F (degreeValues (standardPowerSum1995 q₀ L) (n + 1)) =
      Algebra.adjoin F (degreeValues (universalStandardMinor q₀ n) (n + 1)) :=
    adjoin_degreeValues_eq_of_newton (q := q₀) rfl hwt (fun j hj hjn =>
      standardMatrixQuantumNewton1995 (standardGenericParameter K).ne_zero n L hre
        standardGenericParameter_diag_ne_zero hwt hj hjn)
  exact (standardGeneric_center_eq_adjoin_powerSums_of_no_parameter_torsion hreg).trans hp

/-- Every generic central element is a polynomial in the characteristic coefficients. -/
theorem standardGenericMinorParameters_surjective_of_no_parameter_torsion (n : ℕ)
    (hreg : Function.Injective (fun x : LaurentReflection K n => π • x)) :
    Function.Surjective (standardMinorParameters (standardGenericParameter K).ne_zero n
      standardGenericParameter_diag_ne_zero
      (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk)) := by
  let A := Reflection.Algebra (standardR (ι := Fin (n + 1)) q₀)
  let f := standardMinorParameters (standardGenericParameter K).ne_zero n
    standardGenericParameter_diag_ne_zero
    (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk)
  let g : MvPolynomial (Fin (n + 1)) F →ₐ[F] A := (Subalgebra.center F A).val.comp f
  intro x
  have hg : Algebra.adjoin F (degreeValues (universalStandardMinor q₀ n) (n + 1)) ≤ g.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨k, hk, hkn, rfl⟩
    let j : Fin (n + 1) := ⟨n + 1 - k, by omega⟩
    refine ⟨MvPolynomial.X j, ?_⟩
    change (f (MvPolynomial.X j)).val = _
    rw [show (f (MvPolynomial.X j)).val = universalStandardMinor q₀ n (n + 1 - j.val) from
      standardMinorParameters_X _ _ _ _ _]
    congr 1
    dsimp [j]
    omega
  have hx : x.val ∈ g.range := hg <|
    (standardGeneric_center_eq_adjoin_minors_of_no_parameter_torsion n hreg) ▸ x.property
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, Subtype.ext hp⟩

/-- Under classical parameter cancellation, the generic center is a polynomial
algebra, with variables sent to the characteristic coefficients. -/
def standardGenericCenterEquivOfNoParameterTorsion (n : ℕ)
    (hreg : ∀ m ≤ n, Function.Injective (fun x : LaurentReflection K m => π • x)) :
    MvPolynomial (Fin (n + 1)) F ≃ₐ[F]
      Subalgebra.center F (Reflection.Algebra (standardR (ι := Fin (n + 1)) q₀)) :=
  AlgEquiv.ofBijective (standardMinorParameters (standardGenericParameter K).ne_zero n
    standardGenericParameter_diag_ne_zero (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk))
    ⟨standardGenericMinorParameters_injective_of_no_parameter_torsion n (fun m _ hm x hx =>
        hreg m hm (hx.trans (show π • (0 : LaurentReflection K m) = 0 by
          change (algebraMap K[T;T⁻¹] (LaurentReflection K m) π) * 0 = 0
          rw [mul_zero]).symm)),
      standardGenericMinorParameters_surjective_of_no_parameter_torsion n (hreg n le_rfl)⟩

@[simp] theorem standardGenericCenterEquivOfNoParameterTorsion_X (n : ℕ)
    (hreg : ∀ m ≤ n, Function.Injective (fun x : LaurentReflection K m => π • x))
    (j : Fin (n + 1)) :
    (standardGenericCenterEquivOfNoParameterTorsion n hreg (MvPolynomial.X j)).val =
      universalStandardMinor q₀ n (n + 1 - j.val) :=
  standardMinorParameters_X (standardGenericParameter K).ne_zero n
    standardGenericParameter_diag_ne_zero
    (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero k hk) j

/-- The monodromy PBW basis makes the classical parameter difference regular. -/
theorem standardLaurent_parameterDifference_smul_injective {I : Type*} [Fintype I] [LinearOrder I] :
    Function.Injective (fun x : StandardLaurentReflection K I => π • x) := by
  have hreg := StandardPBW.laurent_free_iff_no_parameter_torsion.mp
    (StandardPBW.laurentReflection_free (K := K) (I := I))
  intro x y h
  apply sub_eq_zero.mp
  apply hreg
  change algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) π * x =
    algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) π * y at h
  change algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) π * (x - y) = 0
  rw [mul_sub, h, sub_self]

/-- At the generic parameter, the characteristic coefficients generate the full center. -/
theorem standardGeneric_center_eq_adjoin_minors (n : ℕ) :
    Subalgebra.center F (Reflection.Algebra (standardR (ι := Fin (n + 1)) q₀)) =
      Algebra.adjoin F (degreeValues (universalStandardMinor q₀ n) (n + 1)) :=
  standardGeneric_center_eq_adjoin_minors_of_no_parameter_torsion n
    standardLaurent_parameterDifference_smul_injective

/-- At the generic parameter the full center is the polynomial algebra on
the characteristic coefficients. -/
def standardGenericCenterEquiv (n : ℕ) :
    MvPolynomial (Fin (n + 1)) F ≃ₐ[F]
      Subalgebra.center F (Reflection.Algebra (standardR (ι := Fin (n + 1)) q₀)) :=
  standardGenericCenterEquivOfNoParameterTorsion n (fun _ _ => standardLaurent_parameterDifference_smul_injective)

@[simp] theorem standardGenericCenterEquiv_X (n : ℕ) (j : Fin (n + 1)) :
    (standardGenericCenterEquiv n (MvPolynomial.X j)).val =
      universalStandardMinor q₀ n (n + 1 - j.val) :=
  standardGenericCenterEquivOfNoParameterTorsion_X _ _ _

/-- The monodromy PBW basis discharges the cancellation premise in the
associative-deformation proof of the Jacobi identity. -/
theorem reflectionJacobiator_eq_zero {I : Type*} [Fintype I] [LinearOrder I]
    (f g h : MatrixCoordinates I K) : reflectionJacobiator f g h = 0 :=
  reflectionJacobiator_eq_zero_of_laurent_regular standardLaurent_parameterDifference_smul_injective f g h

end

end QuantumCharacteristicIdentities
