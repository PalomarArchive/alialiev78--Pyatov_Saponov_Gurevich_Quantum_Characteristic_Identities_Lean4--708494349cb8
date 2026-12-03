module

public import QuantumCharacteristicIdentities.StandardGenericCenter
public import QuantumCharacteristicIdentities.StandardCenterBaseChange
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Basic

/-! # Transport of the generic center to field extensions -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {E : Type*} [Field E]
  [Algebra (StandardGenericField K) E]

local notation "F" => StandardGenericField K
local notation "q₀" => (standardGenericParameter K : F)
local notation "q₁" => (algebraMap F E q₀)

omit [CharZero K] in
private theorem map_standardR {I : Type*} [LinearOrder I] :
    (standardR (ι := I) q₀).map (algebraMap F E) = standardR q₁ := by
  ext a b
  simp only [Matrix.map_apply, standardR_apply]
  split_ifs <;> simp

private def fbase {I : Type*} [LinearOrder I] [Fintype I] :
    Reflection.Algebra (standardR (ι := I) q₀) →+*
      Reflection.Algebra (standardR (ι := I) q₁) :=
  (Reflection.braidCongr (map_standardR (K := K) (E := E))).toRingHom.comp
    (Reflection.baseChangeMap (S := E) (standardR q₀))

omit [CharZero K] in
private theorem fbase_generators {I : Type*} [LinearOrder I] [Fintype I] (i j : I) :
    fbase (K := K) (E := E) (Reflection.generators (standardR q₀) i j) =
      Reflection.generators (standardR q₁) i j := by
  change Reflection.braidCongr map_standardR
    (Reflection.baseChangeMap (standardR (ι := I) q₀) (Reflection.generators (standardR q₀) i j)) = _
  rw [Reflection.baseChangeMap_generators, Reflection.braidCongr_generators]

omit [CharZero K] in
private theorem fbase_scalar {I : Type*} [LinearOrder I] [Fintype I] (a : F) :
    fbase (K := K) (E := E) (algebraMap F (Reflection.Algebra (standardR (ι := I) q₀)) a) =
      algebraMap E _ (algebraMap F E a) := by
  change Reflection.braidCongr map_standardR
    (Reflection.baseChangeMap (standardR (ι := I) q₀) (algebraMap F _ a)) = _
  rw [Reflection.baseChangeMap_scalar, AlgEquiv.commutes]

omit [CharZero K] in
private theorem fbase_powerSum (n k : ℕ) :
    fbase (K := K) (E := E) (standardPowerSum1995 q₀
      (Reflection.generators (standardR (ι := Fin (n + 1)) q₀)) k) =
      standardPowerSum1995 q₁ (Reflection.generators (standardR (ι := Fin (n + 1)) q₁)) k := by
  let L₀ := Reflection.generators (standardR (ι := Fin (n + 1)) q₀)
  let L₁ := Reflection.generators (standardR (ι := Fin (n + 1)) q₁)
  let f := fbase (K := K) (E := E) (I := Fin (n + 1))
  have hL : L₀.map f = L₁ := Matrix.ext (fbase_generators (K := K) (E := E))
  have hp (i j : Fin (n + 1)) : f ((L₀ ^ k) i j) = (L₁ ^ k) i j := by
    change ((L₀ ^ k).map f) i j = _
    rw [Matrix.map_pow, hL]
  change f (standardPowerSum1995 q₀ L₀ k) = standardPowerSum1995 q₁ L₁ k
  simp only [standardPowerSum1995, standardTrace1995, Trace.weighted_diagonal, map_mul, map_sum]
  simp only [f, fbase_scalar, map_zpow₀, standardDEntry, hp]

/-- For any field extension of the generic parameter field, the standard
characteristic coefficients generate the full center at the extended parameter. -/
theorem standardGenericExtension_center_eq_adjoin (n : ℕ) :
    Subalgebra.center E (Reflection.Algebra (standardR (ι := Fin (n + 1)) q₁)) =
      Algebra.adjoin E (degreeValues (universalStandardMinor q₁ n) (n + 1)) := by
  let s₀ := standardPowerSum1995 q₀ (Reflection.generators (standardR (ι := Fin (n + 1)) q₀))
  let L₁ := Reflection.generators (standardR (ι := Fin (n + 1)) q₁)
  let s₁ := standardPowerSum1995 q₁ L₁
  let R : Matrix (Fin (n + 1) × Fin (n + 1)) _ F := standardR q₀
  have hf₀ : Subalgebra.center F (Reflection.Algebra R) =
      Algebra.adjoin F (degreeValues s₀ (n + 1)) :=
    standardGeneric_center_eq_adjoin_powerSums_of_no_parameter_torsion
      standardLaurent_parameterDifference_smul_injective
  have hf := Reflection.baseChange_center_eq_adjoin (S := E) R (degreeValues s₀ (n + 1)) hf₀
  let e := Reflection.braidCongr (map_standardR (K := K) (E := E) (I := Fin (n + 1)))
  have hset : fbase (K := K) (E := E) '' degreeValues s₀ (n + 1) =
      degreeValues s₁ (n + 1) := by
    ext x
    constructor
    · rintro ⟨_, ⟨k, hk, hkn, rfl⟩, rfl⟩
      exact ⟨k, hk, hkn, (fbase_powerSum n k).symm⟩
    · rintro ⟨k, hk, hkn, rfl⟩
      exact ⟨s₀ k, ⟨k, hk, hkn, rfl⟩, fbase_powerSum n k⟩
  have hcenter : Subalgebra.center E (Reflection.Algebra (standardR (ι := Fin (n + 1)) q₁)) =
      Algebra.adjoin E (degreeValues s₁ (n + 1)) := by
    rw [← Subalgebra.map_center_eq e, hf, AlgHom.map_adjoin, Set.image_image]
    change Algebra.adjoin E (fbase (K := K) (E := E) '' _) = _
    rw [hset]
  rw [hcenter]
  have hq₁ : q₁ ≠ 0 := (map_ne_zero (algebraMap F E)).mpr (standardGenericParameter K).ne_zero
  have hd₁ : q₁ + q₁⁻¹ ≠ 0 := by
    simpa only [map_add, map_inv₀] using (map_ne_zero (algebraMap F E)).mpr
      (standardGenericParameter_diag_ne_zero (K := K))
  have hw₁ (k : ℕ) (hk : 0 < k) (_ : k ≤ n + 1) : newtonWeight q₁ k ≠ 0 := by
    apply newtonWeight_ne_zero_of_not_root_of_unity q₁ hq₁ _ hk
    intro d hd
    simpa only [map_pow, map_one] using ((algebraMap F E).injective.ne
      (standardGenericParameter_pow_ne_one (K := K) d hd))
  exact standardAdjoin_eq_of_newton hq₁ n L₁ (Reflection.generators_satisfy _) hd₁ hw₁

section Transcendental

variable {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]

omit [CharZero k] in
private theorem laurentEval_injective_of_transcendental (q : Lˣ) (hq : Transcendental k (q : L)) :
    Function.Injective (LaurentPolynomial.eval₂ (algebraMap k L) q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  induction a using LaurentPolynomial.induction_on_mul_T with
  | _ p n =>
    intro ha
    rw [map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T] at ha
    have hp : Polynomial.aeval (q : L) p = 0 :=
      (mul_eq_zero.mp ha).resolve_right (q ^ (-n : ℤ)).ne_zero
    rw [(transcendental_iff.mp hq) p hp, map_zero, zero_mul]

/-- If the parameter is transcendental over a characteristic-zero subfield,
the standard characteristic coefficients generate the entire center. -/
theorem standard_center_eq_adjoin_of_transcendental (n : ℕ) (q : Lˣ)
    (hq : Transcendental k (q : L)) :
    Subalgebra.center L (Reflection.Algebra (standardR (ι := Fin (n + 1)) (q : L))) =
      Algebra.adjoin L (degreeValues (universalStandardMinor (q : L) n) (n + 1)) := by
  let f : StandardGenericField k →+* L :=
    IsFractionRing.lift (laurentEval_injective_of_transcendental q hq)
  let : Algebra (StandardGenericField k) L := f.toAlgebra
  have hf : algebraMap (StandardGenericField k) L (standardGenericParameter k : StandardGenericField k) =
      (q : L) := by
    rw [standardGenericParameter_val]
    change f (algebraMap k[T;T⁻¹] (StandardGenericField k) (LaurentPolynomial.T 1)) = _
    dsimp only [f]
    rw [IsFractionRing.lift, IsLocalization.lift_eq]
    simp
  exact hf ▸ standardGenericExtension_center_eq_adjoin (K := k) (E := L) n

end Transcendental

end

end QuantumCharacteristicIdentities
