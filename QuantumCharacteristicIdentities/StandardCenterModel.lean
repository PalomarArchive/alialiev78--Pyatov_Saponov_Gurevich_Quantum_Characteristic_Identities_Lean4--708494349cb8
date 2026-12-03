module

public import QuantumCharacteristicIdentities.StandardCenterPresentation
public import QuantumCharacteristicIdentities.StandardCenterSkew

/-!
# Rank-two reflection equation in a skew Laurent ring

The normalized trace and determinant become commuting constant variables.
The two off-diagonal entries are represented by a shift and by the inverse
shift multiplied by the quadratic Weyl polynomial.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RankTwo

open Polynomial Reflection
open scoped Polynomial

noncomputable section

variable {K B : Type*} [Field K] [CommRing B] [_root_.Algebra K B]

/-- The parameter of the dilation is the base-field element `q²`. -/
def laurentQ (q : Kˣ) : Bˣ := Units.map (algebraMap K B).toMonoidHom (q ^ 2)

@[simp] theorem laurentQ_val (q : Kˣ) : (laurentQ (B := B) q : B) = algebraMap K B ((q : K) ^ 2) := rfl

@[simp] theorem laurentQ_inv_val (q : Kˣ) :
    ((laurentQ (B := B) q)⁻¹ : Bˣ).val = algebraMap K B (((q : K)⁻¹) ^ 2) := by
  simp only [laurentQ, ← map_inv, ← inv_pow]
  change algebraMap K B (((q⁻¹ : Kˣ) ^ 2 : Kˣ) : K) = _
  simp

/-- The quadratic polynomial giving the product of the lowering and raising entries. -/
def laurentQuadratic (q : Kˣ) (t δ : B) : B[X] :=
  (C (algebraMap K B (((q : K)⁻¹) ^ 2)) * X) *
    (C t - C (algebraMap K B (((q : K)⁻¹) ^ 2)) * X) - C δ

/-- The matrix that represents the standard rank-two algebra in the Laurent ring. -/
def laurentMatrix (q : Kˣ) (t δ : B) : Matrix (Fin 2) (Fin 2) (DilatedLaurent (laurentQ (B := B) q)) :=
  weylMatrix (q : K)
    (dilatedTerm _ 0 X)
    (dilatedTerm _ 1 1)
    (dilatedTerm _ (-1) (laurentQuadratic q t δ))
    (dilatedTerm _ 0 (C t))

private theorem invSq_mul_sq (q : Kˣ) : ((q : K)⁻¹) ^ 2 * (q : K) ^ 2 = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ q.ne_zero, one_pow]

private theorem dilate_laurentQuadratic (q : Kˣ) (t δ : B) :
    dilate ((laurentQ (B := B) q : B)) (laurentQuadratic q t δ) = X * (C t - X) - C δ := by
  have he : dilate ((laurentQ (B := B) q : B)) (C (algebraMap K B (((q : K)⁻¹) ^ 2)) * X) = X := by
    rw [map_mul, dilate_C, dilate_X, ← mul_assoc, laurentQ_val, ← map_mul, ← map_mul, invSq_mul_sq,
      map_one, map_one, one_mul]
  rw [laurentQuadratic, map_sub, map_mul, he, map_sub, he, dilate_C, dilate_C]

/-- The five Laurent monomials satisfy the rank-two Weyl relations. -/
theorem laurent_weylRelations (q : Kˣ) (t δ : B) :
    WeylRelations (q : K)
      (dilatedTerm (laurentQ q) 0 X) (dilatedTerm (laurentQ q) 1 1)
      (dilatedTerm (laurentQ q) (-1) (laurentQuadratic q t δ))
      (dilatedTerm (laurentQ q) 0 (C t)) (dilatedTerm (laurentQ q) 0 (C δ)) := by
  let r := laurentQ (B := B) q
  let F := laurentQuadratic q t δ
  change WeylRelations (q : K) (dilatedTerm r 0 X) (dilatedTerm r 1 1) (dilatedTerm r (-1) F)
    (dilatedTerm r 0 (C t)) (dilatedTerm r 0 (C δ))
  have hconst (z : ℤ) (p : B[X]) (b : B) : Commute (dilatedTerm r 0 (C b)) (dilatedTerm r z p) := by
    change _ * _ = _ * _
    simp only [dilatedTerm_mul, zero_add, add_zero, zpow_zero, Units.val_one,
      dilate_one, dilate_C, mul_comm (C b)]
  have hplus : ((r ^ (1 : ℤ) : Bˣ) : B) = algebraMap K B ((q : K) ^ 2) := by
    simp [r]
  have hminus : ((r ^ (-1 : ℤ) : Bˣ) : B) = algebraMap K B (((q : K)⁻¹) ^ 2) := by
    simp [r]
  have hs (k : K) (z : ℤ) (p : B[X]) :
      k • dilatedTerm r z p = dilatedTerm r z (C (algebraMap K B k) * p) := by
    rw [dilatedTerm_smul, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hunit : C (algebraMap K B ((q : K) ^ 2)) * C (algebraMap K B (((q : K)⁻¹) ^ 2)) = 1 := by
    rw [← map_mul, ← map_mul, mul_comm, invSq_mul_sq, map_one, map_one]
  refine ⟨?_, ?_, hconst _ _ _, hconst _ _ _, hconst _ _ _, hconst _ _ _, hconst _ _ _, hconst _ _ _,
    hconst _ _ _, ?_, ?_⟩
  · simp only [dilatedTerm_mul, zero_add, add_zero, hplus, dilate_X, zpow_zero, Units.val_one,
      dilate_one, mul_one, one_mul, hs]
  · simp only [dilatedTerm_mul, zero_add, add_zero, hminus, dilate_X, zpow_zero, Units.val_one,
      dilate_one, hs]
    apply congrArg (dilatedTerm r (-1))
    calc
      X * F = (C (algebraMap K B ((q : K) ^ 2)) * C (algebraMap K B (((q : K)⁻¹) ^ 2))) * (X * F) := by
        rw [hunit, one_mul]
      _ = _ := by ring
  · simp only [dilatedTerm_mul, show (-1 : ℤ) + 1 = 0 by decide, map_one, mul_one,
      hs, ← dilatedTerm_zero_sub, zero_add, zpow_zero, Units.val_one, dilate_one,
      F, laurentQuadratic, mul_assoc]
  · simp only [dilatedTerm_mul, show (1 : ℤ) + -1 = 0 by decide, one_mul, ← dilatedTerm_zero_sub,
      zero_add, zpow_zero, Units.val_one, dilate_one, zpow_one, r, F, dilate_laurentQuadratic]

/-- The universal map into the Laurent model, with arbitrary specified
constant trace and determinant in a commutative base algebra. -/
def laurentRepresentation (q : Kˣ) (t δ : B) :
    Reflection.Algebra (braid (q : K)) →ₐ[K] DilatedLaurent (laurentQ (B := B) q) :=
  Reflection.lift _ (laurentMatrix q t δ) (weylMatrix_satisfies _ q.ne_zero (laurent_weylRelations q t δ))

@[simp] theorem laurentRepresentation_entry (q : Kˣ) (t δ : B) (i j : Fin 2) :
    laurentRepresentation q t δ (generators (braid (q : K)) i j) = laurentMatrix q t δ i j := by
  exact lift_generators _ _ _ i j

@[simp] theorem laurentRepresentation_trace (q : Kˣ) (t δ : B) :
    laurentRepresentation q t δ (sigma₁ (q : K) (generators (braid (q : K)))) =
      dilatedTerm (laurentQ q) 0 (C t) := by
  calc
    _ = sigma₁ (q : K) (laurentMatrix q t δ) := by
      simp only [sigma₁, map_add, map_smul, laurentRepresentation_entry]
    _ = _ := sigma₁_weylMatrix _ _ _ _ _

@[simp] theorem laurentRepresentation_det (q : Kˣ) (t δ : B) :
    laurentRepresentation q t δ (sigma₂ (q : K) (generators (braid (q : K)))) =
      dilatedTerm (laurentQ q) 0 (C δ) := by
  calc
    _ = sigma₂ (q : K) (laurentMatrix q t δ) := by
      simp only [sigma₂, map_sub, map_mul, map_smul, laurentRepresentation_entry]
    _ = _ := sigma₂_weylMatrix _ (laurent_weylRelations q t δ)

/-- The polynomial algebra in the names of the trace and determinant. Its
inner variable is the trace and its outer variable the determinant. -/
abbrev CenterParameters (K : Type*) [Field K] := K[X][X]

/-- Evaluate the two variables at the trace and determinant in the center. -/
def centerParameters (q : Kˣ) : CenterParameters K →+* Subalgebra.center K (Reflection.Algebra (braid (q : K))) :=
  let t : Subalgebra.center K (Reflection.Algebra (braid (q : K))) :=
    ⟨sigma₁ (q : K) (generators _), universal_sigma₁_central (q : K) q.ne_zero⟩
  let δ : Subalgebra.center K (Reflection.Algebra (braid (q : K))) :=
    ⟨sigma₂ (q : K) (generators _), universal_sigma₂_central (q : K) q.ne_zero⟩
  eval₂RingHom ((aeval t : K[X] →ₐ[K] _).toRingHom) δ

/-- The same evaluation with values in the universal reflection algebra. -/
def centerParametersVal (q : Kˣ) : CenterParameters K →+* Reflection.Algebra (braid (q : K)) :=
  (Subalgebra.center K (Reflection.Algebra (braid (q : K)))).val.toRingHom.comp (centerParameters q)

@[simp] theorem centerParametersVal_trace (q : Kˣ) :
    centerParametersVal q (C (X : K[X])) = sigma₁ (q : K) (generators _) := by
  simp [centerParametersVal, centerParameters]

@[simp] theorem centerParametersVal_det (q : Kˣ) :
    centerParametersVal q X = sigma₂ (q : K) (generators _) := by
  simp [centerParametersVal, centerParameters]

@[simp] theorem centerParametersVal_algebraMap (q : Kˣ) (x : K) :
    centerParametersVal q (algebraMap K (CenterParameters K) x) =
       algebraMap K (Reflection.Algebra (braid (q : K))) x := by
  simp [centerParametersVal, centerParameters, Polynomial.algebraMap_apply]

/-- The coefficient-polynomial injection into Laurent degree zero. -/
def dilatedTermConstant (r : Bˣ) : B[X] →+* DilatedLaurent r :=
  (SkewMonoidAlgebra.singleOneRingHom : DilatedCoefficients r →+* DilatedLaurent r)

@[simp] theorem dilatedTermConstant_apply (r : Bˣ) (p : B[X]) :
    dilatedTermConstant r p = dilatedTerm r 0 p := rfl

/-- The Laurent model with a freely chosen trace and determinant. -/
def freeLaurentRepresentation (q : Kˣ) :
    Reflection.Algebra (braid (q : K)) →ₐ[K] DilatedLaurent (laurentQ (B := CenterParameters K) q) :=
  laurentRepresentation q (C (X : K[X])) X

/-- The two central coefficients are free variables in the Laurent model. -/
theorem freeLaurentRepresentation_parameters (q : Kˣ) (p : CenterParameters K) :
    freeLaurentRepresentation q (centerParametersVal q p) = dilatedTerm (laurentQ q) 0 (C p) := by
  let r := laurentQ (B := CenterParameters K) q
  let F := (freeLaurentRepresentation q).toRingHom.comp (centerParametersVal q)
  let G := (dilatedTermConstant r).comp C
  have h : F = G := by
    apply Polynomial.ringHom_ext
    · have hinner : F.comp C = G.comp C := by
        apply Polynomial.ringHom_ext
        · intro a
          change (freeLaurentRepresentation q) (centerParametersVal q (algebraMap K (CenterParameters K) a)) =
            dilatedTerm r 0 (C (algebraMap K (CenterParameters K) a))
          rw [centerParametersVal_algebraMap, AlgHom.commutes]
          rfl
        · change freeLaurentRepresentation q (centerParametersVal q (C (X : K[X]))) =
            dilatedTerm r 0 (C (C (X : K[X])))
          rw [centerParametersVal_trace]
          exact laurentRepresentation_trace q _ _
      exact fun a => DFunLike.congr_fun hinner a
    · change freeLaurentRepresentation q (centerParametersVal q X) = dilatedTerm r 0 (C X)
      rw [centerParametersVal_det]
      exact laurentRepresentation_det q _ _
  exact DFunLike.congr_fun h p

/-- The trace and determinant of the rank-two universal algebra are
algebraically independent over the base field. -/
theorem centerParameters_injective (q : Kˣ) : Function.Injective (centerParameters q) := by
  intro p p' h
  have h' : centerParametersVal q p = centerParametersVal q p' := congrArg (fun x => x.val) h
  have he := congrArg (freeLaurentRepresentation q) h'
  rw [freeLaurentRepresentation_parameters, freeLaurentRepresentation_parameters] at he
  apply C_injective
  exact SkewMonoidAlgebra.single_injective (k := DilatedCoefficients (laurentQ (B := CenterParameters K) q))
    (1 : Multiplicative ℤ) he

/-- For a generic parameter, faithfulness of the standard Laurent realization
would imply that its two characteristic coefficients generate the entire center. -/
theorem centerParameters_surjective_of_faithful (q : Kˣ)
    (hq : ∀ j : ℤ, j ≠ 0 → (q ^ 2) ^ j ≠ 1)
    (hinj : Function.Injective (freeLaurentRepresentation q)) : Function.Surjective (centerParameters q) := by
  intro z
  let B := CenterParameters K
  let r := laurentQ (B := B) q
  let f := freeLaurentRepresentation q
  have hr (j : ℤ) (hj : j ≠ 0) : r ^ j ≠ 1 := by
    intro he
    apply hq j hj
    apply Units.ext
    have hz := congrArg (fun u : Bˣ => u.val) he
    have hinjK : Function.Injective (algebraMap K B) := FaithfulSMul.algebraMap_injective K B
    apply hinjK
    rw [Units.val_one, map_one]
    change ((Units.map (algebraMap K B).toMonoidHom (q ^ 2)) ^ j).val = (1 : B) at hz
    rw [← map_zpow] at hz
    exact hz
  have h (x : Reflection.Algebra (braid (q : K))) : Commute (f z.val) (f x) :=
    ((show Commute x z.val from Subalgebra.mem_center_iff.mp z.property x).symm).map f
  have h₁ := h (generators (braid (q : K)) 0 0)
  have h₂ := h (generators (braid (q : K)) 0 1)
  change Commute (f z.val) (laurentRepresentation q (C (X : K[X])) X (generators _ 0 0)) at h₁
  change Commute (f z.val) (laurentRepresentation q (C (X : K[X])) X (generators _ 0 1)) at h₂
  rw [laurentRepresentation_entry] at h₁ h₂
  change Commute (f z.val) (SkewMonoidAlgebra.single (1 : Multiplicative ℤ) (X : DilatedCoefficients r)) at h₁
  change Commute (f z.val) (SkewMonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) at h₂
  obtain ⟨p, hp⟩ := dilatedLaurent_centralizer r hr (f z.val) h₁ h₂
  refine ⟨p, Subtype.ext (hinj ?_)⟩
  exact (freeLaurentRepresentation_parameters q p).trans hp.symm

end

end QuantumCharacteristicIdentities.RankTwo
