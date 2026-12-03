module

public import QuantumCharacteristicIdentities.StandardLaurentPoisson
public import QuantumCharacteristicIdentities.StandardPoissonJacobi

/-! # Jacobi from the regularity of the Laurent deformation

Cancellation by the deformation parameter lets the associative commutator
Jacobi identity descend to the first-order bracket.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

local notation "ℒ" => K[T;T⁻¹]
local notation "𝒜" => StandardLaurentReflection K I
local notation "π" => (laurentParameterDifference (1 : Kˣ))

/-- Under cancellation of the Laurent parameter at the classical fiber,
the first-order reflection bracket satisfies Jacobi on all polynomials. -/
theorem reflectionJacobiator_eq_zero_of_laurent_regular
    (hπ : Function.Injective (fun z : 𝒜 => π • z))
    (f g h : MatrixCoordinates I K) :
    reflectionJacobiator f g h = 0 := by
  apply reflectionJacobiator_eq_zero_of_coordinates
  intro a b c
  let L := Reflection.generators (standardLaurentBraid (K := K) (I := I))
  let x := L a.1 a.2
  let y := L b.1 b.2
  let z := L c.1 c.2
  obtain ⟨u, hu, hu₀⟩ := standardLaurent_dividedGeneratorComm (K := K) a b
  obtain ⟨v, hv, hv₀⟩ := standardLaurent_dividedGeneratorComm (K := K) b c
  obtain ⟨w, hw, hw₀⟩ := standardLaurent_dividedGeneratorComm (K := K) c a
  obtain ⟨U, hU⟩ := laurentComm_divisible u z
  obtain ⟨V, hV⟩ := laurentComm_divisible v x
  obtain ⟨W, hW⟩ := laurentComm_divisible w y
  have hnest (a b c u s : 𝒜) (hu : π • u = a * b - b * a)
      (hs : π • s = u * c - c * u) :
      π • (π • s) = (a * b - b * a) * c - c * (a * b - b * a) := by
    rw [hs, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hu]
  have hzero : π • (π • (U + V + W)) = 0 := by
    change algebraMap ℒ 𝒜 π * (algebraMap ℒ 𝒜 π * (U + V + W)) = 0
    simp only [mul_add]
    change π • (π • U) + π • (π • V) + π • (π • W) = 0
    rw [hnest x y z u U hu hU, hnest y z x v V hv hV, hnest z x y w W hw hW]
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  have h0 : π • (π • (0 : 𝒜)) = 0 := by
    change algebraMap ℒ 𝒜 π * (algebraMap ℒ 𝒜 π * 0) = 0
    rw [mul_zero, mul_zero]
  have hsum : U + V + W = 0 := hπ (hπ (hzero.trans h0.symm))
  have hsum₀ := congrArg (standardLaurentToCoordinates (K := K) (I := I)) hsum
  have heU := standardLaurentToCoordinates_dividedComm_generator hπ u c U hU
  have heV := standardLaurentToCoordinates_dividedComm_generator hπ v a V hV
  have heW := standardLaurentToCoordinates_dividedComm_generator hπ w b W hW
  rw [map_add, map_add, map_zero, heU, heV, heW, hu₀, hv₀, hw₀] at hsum₀
  exact hsum₀

end QuantumCharacteristicIdentities
