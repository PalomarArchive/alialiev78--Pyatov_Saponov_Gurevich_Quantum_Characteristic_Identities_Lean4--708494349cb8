module

public import QuantumCharacteristicIdentities.StandardLaurentCentralLifts
public import QuantumCharacteristicIdentities.StandardLaurentGrading
public import QuantumCharacteristicIdentities.StandardLaurentCenterNakayama
public import QuantumCharacteristicIdentities.StandardPBWCriterion
import Mathlib.Algebra.Polynomial.Coeff

/-! # Homogeneity of the integral quantum power sums -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

local notation "ℒ" => K[T;T⁻¹]
local notation "R₀" => (standardLaurentBraid (K := K) (I := Fin (n + 1)))
local notation "𝒜" => StandardLaurentReflection K (Fin (n + 1))
local notation "π" => (laurentParameterDifference (1 : Kˣ))

/-- The integral trace of the `k`-th matrix power is homogeneous of degree `k`. -/
theorem reflectionPolynomialScaling_powerSum (k : ℕ) :
    reflectionPolynomialScaling R₀ (standardLaurentPowerSum K n k) =
      Polynomial.X ^ k * Polynomial.C (standardLaurentPowerSum K n k) := by
  let L := Reflection.generators R₀
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial 𝒜) := Matrix.scalar _ Polynomial.X
  let f : 𝒜 →ₐ[ℒ] Polynomial 𝒜 := reflectionPolynomialScaling R₀
  let c : 𝒜 →ₐ[ℒ] Polynomial 𝒜 := Polynomial.CAlgHom
  have hm : f.mapMatrix L = P * c.mapMatrix L := by
    apply Matrix.ext
    intro i j
    dsimp only [P]
    rw [AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.map_apply]
    exact reflectionPolynomialScaling_generator R₀ i j
  have hc : Commute P (c.mapMatrix L) := Matrix.scalar_commute _ Polynomial.commute_X _
  have hp (i j : Fin (n + 1)) : f ((L ^ k) i j) = Polynomial.X ^ k * Polynomial.C ((L ^ k) i j) := by
    change (f.mapMatrix (L ^ k)) i j = _
    rw [map_pow, hm, hc.mul_pow]
    dsimp only [P]
    rw [← map_pow, Matrix.scalar_apply, Matrix.diagonal_mul,
      ← map_pow, AlgHom.mapMatrix_apply, Matrix.map_apply]
    rfl
  change f (standardLaurentPowerSum K n k) = _
  unfold standardLaurentPowerSum
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, f.commutes, hp, map_mul]
  let a := algebraMap ℒ 𝒜 (LaurentPolynomial.T (2 * (i.val : ℤ) - 2 * (n : ℤ)))
  let b := (L ^ k) i i
  change Polynomial.C a * (Polynomial.X ^ k * Polynomial.C b) =
      Polynomial.X ^ k * (Polynomial.C a * Polynomial.C b)
  rw [← mul_assoc, ((Polynomial.commute_X (Polynomial.C a)).pow_left k).eq.symm, mul_assoc]

/-- The integral characteristic subalgebra, in its quantum trace presentation. -/
def laurentTraceSubalgebra (K : Type*) [Field K] (n : ℕ) :
    Subalgebra K[T;T⁻¹] (StandardLaurentReflection K (Fin (n + 1))) :=
  Algebra.adjoin _ (degreeValues (standardLaurentPowerSum K n) (n + 1))

theorem laurentTraceSubalgebra_le_center [Module.Flat ℒ 𝒜] :
    laurentTraceSubalgebra K n ≤ Subalgebra.center ℒ 𝒜 := by
  apply Algebra.adjoin_le
  rintro _ ⟨k, _, _, rfl⟩
  exact standardLaurentPowerSum_mem_center_of_flat k

/-- Each homogeneous component of a trace polynomial is a trace polynomial. -/
theorem laurentTraceSubalgebra_projection {x : 𝒜} (hx : x ∈ laurentTraceSubalgebra K n)
    (d : ℕ) : reflectionDegreeProjection R₀ d x ∈ laurentTraceSubalgebra K n := by
  have hc : ∀ d : ℕ, (reflectionPolynomialScaling R₀ x).coeff d ∈ laurentTraceSubalgebra K n := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk, hkn, rfl⟩ := hx
      intro d
      rw [reflectionPolynomialScaling_powerSum, Polynomial.X_pow_mul_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs
      · exact Algebra.subset_adjoin ⟨k, hk, hkn, rfl⟩
      · exact (laurentTraceSubalgebra K n).zero_mem
    | algebraMap a =>
      intro d
      rw [AlgHom.commutes]
      change (Polynomial.C (algebraMap ℒ 𝒜 a)).coeff d ∈ _
      rw [Polynomial.coeff_C]
      split_ifs
      · exact (laurentTraceSubalgebra K n).algebraMap_mem a
      · exact (laurentTraceSubalgebra K n).zero_mem
    | add x y _ _ hx hy =>
      intro d
      rw [map_add, Polynomial.coeff_add]
      exact (laurentTraceSubalgebra K n).add_mem (hx d) (hy d)
    | mul x y _ _ hx hy =>
      intro d
      rw [map_mul, Polynomial.coeff_mul]
      exact (laurentTraceSubalgebra K n).sum_mem fun j _ =>
        (laurentTraceSubalgebra K n).mul_mem (hx j.1) (hy j.2)
  exact hc d

/-- Cutting off degrees preserves the subalgebra of integral trace powers. -/
theorem laurentTraceSubalgebra_cutoff {x : 𝒜} (hx : x ∈ laurentTraceSubalgebra K n) (d : ℕ) :
    reflectionDegreeCutoff R₀ d x ∈ laurentTraceSubalgebra K n := by
  simp only [reflectionDegreeCutoff, LinearMap.sum_apply]
  exact (laurentTraceSubalgebra K n).sum_mem fun j _ => laurentTraceSubalgebra_projection hx j

local instance : Algebra K 𝒜 := Algebra.compHom 𝒜 LaurentPolynomial.C

/-- The Laurent trace subalgebra contains trace polynomials with constant field coefficients. -/
theorem mem_laurentTraceSubalgebra_of_fieldAdjoin {x : 𝒜}
    (hx : x ∈ Algebra.adjoin K (degreeValues (standardLaurentPowerSum K n) (n + 1))) :
    x ∈ laurentTraceSubalgebra K n := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap k => exact (laurentTraceSubalgebra K n).algebraMap_mem (LaurentPolynomial.C k)
  | add x y _ _ hx hy => exact (laurentTraceSubalgebra K n).add_mem hx hy
  | mul x y _ _ hx hy => exact (laurentTraceSubalgebra K n).mul_mem hx hy

/-- A bounded-degree central element has the same classical specialization as
a trace polynomial in the same bounded-degree piece. -/
theorem laurentBoundedCenter_residue_traceAlgebra [CharZero K] [Module.Free ℒ 𝒜]
    (d : ℕ) (x : 𝒜) (hx : x ∈ centerInSubmodule (reflectionBoundedWords R₀ d)) :
    ∃ y ∈ reflectionBoundedWords R₀ d ⊓ (laurentTraceSubalgebra K n).toSubmodule,
      standardLaurentSpecialize (1 : Kˣ) x = standardLaurentSpecialize (1 : Kˣ) y := by
  obtain ⟨y, hy, z, _, he⟩ := standardLaurent_center_lift_of_free x hx.2
  let g := reflectionDegreeCutoff R₀ d
  have hg := reflectionDegreeCutoff_eq_of_mem R₀ d hx.1
  refine ⟨g y, ⟨laurentReflectionDegreeCutoff_mem d y,
    laurentTraceSubalgebra_cutoff (mem_laurentTraceSubalgebra_of_fieldAdjoin hy) d⟩, ?_⟩
  have hg' : x = g y + π • g z := by
    have h := congrArg g he
    rwa [hg, map_add, map_smul] at h
  conv_lhs => rw [hg']
  rw [map_add]
  change _ + standardLaurentSpecialize (1 : Kˣ) (algebraMap ℒ 𝒜 π * g z) = _
  rw [map_mul, standardLaurentSpecialize_scalar, laurentParameterDifference_eval, map_zero,
    zero_mul, add_zero]

/-- The generic center is generated by the first `N` quantum power sums
if `T - 1` acts injectively on the Laurent reflection algebra. -/
theorem standardGeneric_center_eq_adjoin_powerSums_of_no_parameter_torsion [CharZero K]
    (hreg : Function.Injective (fun x : 𝒜 => π • x)) :
    let F := StandardGenericField K
    let q : F := standardGenericParameter K
    let L := Reflection.generators (standardR (ι := Fin (n + 1)) q)
    Subalgebra.center F (Reflection.Algebra (standardR q)) =
      Algebra.adjoin F (degreeValues (standardPowerSum1995 q L) (n + 1)) := by
  intro F q L
  let _ : Module.Free ℒ 𝒜 := StandardPBW.laurent_free_iff_no_parameter_torsion.mpr fun a ha =>
    hreg (ha.trans (show π • (0 : 𝒜) = 0 by
      change algebraMap ℒ 𝒜 π * 0 = 0
      rw [mul_zero]).symm)
  let U := Algebra.adjoin F (degreeValues (standardPowerSum1995 q L) (n + 1))
  apply le_antisymm
  · intro x hx
    have hcover (d : ℕ) (z : 𝒜) (hz : z ∈ centerInSubmodule (reflectionBoundedWords R₀ d)) :
        ∃ s ∈ (laurentTraceSubalgebra K n).toSubmodule ⊓ centerInSubmodule (reflectionBoundedWords R₀ d),
          standardLaurentSpecialize (1 : Kˣ) z = standardLaurentSpecialize (1 : Kˣ) s := by
      obtain ⟨y, ⟨hdeg, htr⟩, he⟩ := laurentBoundedCenter_residue_traceAlgebra d z hz
      exact ⟨y, ⟨htr, ⟨hdeg, laurentTraceSubalgebra_le_center htr⟩⟩, he⟩
    have hspan := standardLaurentGeneric_center_mem_span_of_bounded_cover
      (laurentTraceSubalgebra K n).toSubmodule hreg hcover x hx
    change x ∈ U
    refine (Submodule.span_le.mpr ?_ : _ ≤ U.toSubmodule) hspan
    rintro _ ⟨y, hy, rfl⟩
    change standardLaurentGenericMap y ∈ U
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨k, hk, hkn, rfl⟩ := hz
      rw [standardLaurentPowerSum_map_of_eval (standardGenericConstants K) (standardGenericParameter K)
        _ L standardLaurentGenericMap_generators standardLaurentGenericMap_scalar]
      exact Algebra.subset_adjoin ⟨k, hk, hkn, rfl⟩
    | algebraMap k =>
      rw [standardLaurentGenericMap_scalar]
      exact U.algebraMap_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact U.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact U.mul_mem ha hb
  · apply Algebra.adjoin_le
    rintro _ ⟨k, _, _, rfl⟩
    exact standardPowerSum1995_mem_center q (standardGenericParameter K).ne_zero k

end

end QuantumCharacteristicIdentities
