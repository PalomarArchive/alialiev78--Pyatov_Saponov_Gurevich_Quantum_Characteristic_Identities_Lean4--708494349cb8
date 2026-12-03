module

public import QuantumCharacteristicIdentities.StandardLaurentPoisson
public import QuantumCharacteristicIdentities.StandardCenterNakayama
public import QuantumCharacteristicIdentities.IndependenceLaurentBaseChange
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # The integral quantum trace powers and the classical image of the center -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial BigOperators TensorProduct

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

local notation "ℒ" => K[T;T⁻¹]
local notation "𝒜" => StandardLaurentReflection K (Fin (n + 1))
local notation "π" => (laurentParameterDifference (1 : Kˣ))

/-- The standard 1995 power sum defined before specialization. -/
def standardLaurentPowerSum (K : Type*) [Field K] (n k : ℕ) :
    StandardLaurentReflection K (Fin (n + 1)) :=
  let L := Reflection.generators (standardLaurentBraid (K := K) (I := Fin (n + 1)))
  ∑ i : Fin (n + 1), algebraMap K[T;T⁻¹] _
    (LaurentPolynomial.T (2 * (i.val : ℤ) - 2 * (n : ℤ))) * (L ^ k) i i

/-- A homomorphism compatible with the generator and parameter evaluations
specializes the Laurent power sum to the standard 1995 normalization. -/
theorem standardLaurentPowerSum_map_of_eval {F B : Type*} [Field F] [Ring B] [Algebra F B]
    (c : K →+* F) (q : Fˣ) (f : 𝒜 →+* B) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) B)
    (hL : ∀ i j, f (Reflection.generators (standardLaurentBraid (K := K)) i j) = L i j)
    (hf : ∀ a : ℒ, f (algebraMap ℒ 𝒜 a) = algebraMap F B (LaurentPolynomial.eval₂ c q a))
    (k : ℕ) : f (standardLaurentPowerSum K n k) = standardPowerSum1995 (q : F) L k := by
  rw [standardLaurentPowerSum, map_sum, standardPowerSum1995, standardTrace1995,
    Trace.weighted_diagonal, Finset.mul_sum]
  have he : (Reflection.generators (standardLaurentBraid (K := K))).map f = L := Matrix.ext hL
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, hf, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val,
    ← Matrix.map_apply (f := f), ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, he,
    ← mul_assoc, ← map_mul, standardDEntry, ← zpow_add₀ q.ne_zero]
  congr 3
  push_cast
  ring

theorem standardLaurentPowerSum_specialize (q : Kˣ) (n k : ℕ) :
    standardLaurentSpecialize q (standardLaurentPowerSum K n k) =
      standardPowerSum1995 (q : K) (Reflection.generators (standardR (q : K))) k :=
  standardLaurentPowerSum_map_of_eval (RingHom.id K) q _ _
    (standardLaurentSpecialize_generators q) (standardLaurentSpecialize_scalar q) k

theorem standardLaurentPowerSum_toCoordinates (n k : ℕ) :
    standardLaurentToCoordinates (standardLaurentPowerSum K n k) =
      Matrix.trace (coordinateMatrix (Fin (n + 1)) K ^ k) := by
  rw [standardLaurentPowerSum_map_of_eval (RingHom.id K) (1 : Kˣ) _ (coordinateMatrix _ _)]
  · exact standardPowerSum1995_one _ _
  · intro i j
    exact standardLaurentToCoordinates_generator (i, j)
  · intro a
    exact standardLaurentToCoordinates_scalar a

local instance : Algebra K 𝒜 := Algebra.compHom 𝒜 LaurentPolynomial.C

/-- Specialization to coordinates, keeping the base field fixed. -/
def standardLaurentToCoordinatesAlg : 𝒜 →ₐ[K] MatrixCoordinates (Fin (n + 1)) K :=
  classicalCoordinateHom.comp (laurentSpecializeAlg 1)

/-- Every classical image of a central Laurent element lifts through the subalgebra
of the first `N` quantum power sums, and the difference is a parameter multiple of
a central element. The hypotheses state the required cancellation and centrality. -/
theorem standardLaurent_center_lift_of_trace_central [CharZero K]
    (hπ : Function.Injective (fun z : 𝒜 => π • z))
    (htrace : ∀ k, 0 < k → k ≤ n + 1 → standardLaurentPowerSum K n k ∈ Subalgebra.center ℒ 𝒜)
    (x : 𝒜) (hx : x ∈ Subalgebra.center ℒ 𝒜) :
    ∃ y ∈ Algebra.adjoin K (degreeValues (standardLaurentPowerSum K n) (n + 1)),
      ∃ z ∈ Subalgebra.center ℒ 𝒜, x = y + π • z := by
  let f : 𝒜 →ₐ[K] MatrixCoordinates (Fin (n + 1)) K := standardLaurentToCoordinatesAlg
  let s := degreeValues (standardLaurentPowerSum K n) (n + 1)
  let t := degreeValues (fun k => Matrix.trace (coordinateMatrix (Fin (n + 1)) K ^ k)) (n + 1)
  have hft : f '' s = t := by
    ext a
    constructor
    · rintro ⟨_, ⟨k, hk, hkn, rfl⟩, rfl⟩
      exact ⟨k, hk, hkn, (standardLaurentPowerSum_toCoordinates n k).symm⟩
    · rintro ⟨k, hk, hkn, rfl⟩
      exact ⟨_, ⟨k, hk, hkn, rfl⟩, standardLaurentPowerSum_toCoordinates n k⟩
  have hmem : f x ∈ (Algebra.adjoin K s).map f := by
    rw [AlgHom.map_adjoin, hft]
    exact (reflectionBracket_central_iff_mem_adjoin_tracePowers n _).mp
      (standardLaurentToCoordinates_bracket_central hπ x hx)
  obtain ⟨y, hy, hfy⟩ := hmem
  have hcy : y ∈ Subalgebra.center ℒ 𝒜 := by
    have hc : Algebra.adjoin K s ≤ Subalgebra.center K 𝒜 := by
      apply Algebra.adjoin_le
      rintro _ ⟨k, hk, hkn, rfl⟩
      exact Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (htrace k hk hkn))
    exact Subalgebra.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp (hc hy))
  have hzero : standardLaurentSpecialize (1 : Kˣ) (x - y) = 0 := by
    apply (classicalReflectionEquiv (K := K) (I := Fin (n + 1))).injective
    rw [map_zero]
    change f (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hfy.symm
  have hd : x - y ∈ standardLaurentFiberIdeal (I := Fin (n + 1)) (1 : Kˣ) := by
    rw [← standardLaurentSpecialize_ker, RingHom.mem_ker]
    exact hzero
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hd
  have hsz : π • z = x - y := by
    change algebraMap ℒ 𝒜 π * z = _
    rw [Algebra.commutes, hz]
  refine ⟨y, hy, z, center_mem_of_regular_smul π hπ ?_, ?_⟩
  · rw [hsz]
    exact (Subalgebra.center ℒ 𝒜).sub_mem hx hcy
  · rw [hsz]
    abel

/-- The Laurent algebra injects into its generic fiber when its coefficient module is flat. -/
theorem standardLaurentGenericMap_injective_of_flat [Module.Flat ℒ 𝒜] :
    Function.Injective (standardLaurentGenericMap (K := K) (I := Fin (n + 1))) := by
  let R := standardLaurentBraid (K := K) (I := Fin (n + 1))
  let F := StandardGenericField K
  have hright : Function.Injective (Algebra.TensorProduct.includeRight : 𝒜 →ₐ[ℒ] F ⊗[ℒ] 𝒜) :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective ℒ F)
  intro a b hab
  apply hright
  apply (Reflection.baseChangeEquiv (S := F) R).injective
  change Reflection.baseChangeEquiv R ((1 : F) ⊗ₜ[ℒ] a) =
    Reflection.baseChangeEquiv R ((1 : F) ⊗ₜ[ℒ] b)
  rw [Reflection.baseChangeEquiv_one_tmul, Reflection.baseChangeEquiv_one_tmul]
  exact (Reflection.braidCongr standardLaurentBraid_map_generic).injective hab

/-- Flatness makes the integral representatives of the quantum power sums central. -/
theorem standardLaurentPowerSum_mem_center_of_flat [Module.Flat ℒ 𝒜] (k : ℕ) :
    standardLaurentPowerSum K n k ∈ Subalgebra.center ℒ 𝒜 := by
  apply Subalgebra.mem_center_iff.mpr
  intro x
  apply standardLaurentGenericMap_injective_of_flat (K := K) (n := n)
  rw [map_mul, map_mul, standardLaurentPowerSum_map_of_eval (standardGenericConstants K)
    (standardGenericParameter K) _ _ standardLaurentGenericMap_generators standardLaurentGenericMap_scalar]
  apply Subalgebra.mem_center_iff.mp
    (standardPowerSum1995_mem_center (standardGenericParameter K : StandardGenericField K)
      (standardGenericParameter K).ne_zero k)

/-- A free Laurent module has exactly the classical trace algebra as the
classical image of its center, with kernel given by `T - 1` times the center. -/
theorem standardLaurent_center_lift_of_free [CharZero K] [Module.Free ℒ 𝒜]
    (x : 𝒜) (hx : x ∈ Subalgebra.center ℒ 𝒜) :
    ∃ y ∈ Algebra.adjoin K (degreeValues (standardLaurentPowerSum K n) (n + 1)),
      ∃ z ∈ Subalgebra.center ℒ 𝒜, x = y + π • z := by
  have : IsDomain ℒ := IsLocalization.Away.isDomain (S := ℒ) (Polynomial.X_ne_zero (R := K))
  have ht : π ≠ (0 : ℒ) := by
    have he : (π : ℒ) = (Polynomial.X - Polynomial.C (1 : K)).toLaurent := by
      simp [laurentParameterDifference]
    rw [he, Polynomial.toLaurent_ne_zero]
    exact Polynomial.X_sub_C_ne_zero 1
  exact standardLaurent_center_lift_of_trace_central (smul_right_injective 𝒜 ht)
    (fun k _ _ => standardLaurentPowerSum_mem_center_of_flat k) x hx

end

end QuantumCharacteristicIdentities
