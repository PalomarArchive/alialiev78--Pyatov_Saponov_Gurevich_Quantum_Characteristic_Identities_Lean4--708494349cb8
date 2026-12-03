module

public import QuantumCharacteristicIdentities.SpecialLinear
public import Mathlib.RingTheory.OreLocalization.Ring

/-!
# Inverting the determinant of the standard reflection equation algebra

The normalized determinant is central for the parameters of the quantum
Newton and characteristic equations. Its powers form an Ore set.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.GeneralLinear

open OreLocalization
open scoped OreLocalization

variable {K : Type*} [Field K]

/-- The standard reflection equation algebra before adjoining the determinant inverse. -/
abbrev Base (q : K) (n : ℕ) := Reflection.Algebra (standardR (ι := Fin (n+1)) q)

/-- The determinant in the universal standard algebra. -/
noncomputable def determinant (q : K) (n : ℕ) : Base q n :=
  standardDeterminant1995 q n (Reflection.generators (standardR q))

theorem determinant_mem_center {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0) :
    determinant q n ∈ Subalgebra.center K (Base q n) :=
  (Subalgebra.center K _).mul_mem ((Subalgebra.center K _).algebraMap_mem _)
    (standardMinors1995_mem_center hq n hdiag hw le_rfl)

/-- Powers of the normalized determinant are the localization denominators. -/
noncomputable def denominators (q : K) (n : ℕ) : Submonoid (Base q n) :=
  Submonoid.powers (determinant q n)

/-- Centrality of the determinant makes its powers an Ore set. -/
@[instance_reducible] noncomputable def oreSet {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0) : OreSet (denominators q n) := by
  have h (r : Base q n) (s : denominators q n) : Commute r (s : Base q n) := by
    obtain ⟨j, hj⟩ := s.property
    rw [← hj]
    exact (show Commute r (determinant q n) from
      Subalgebra.mem_center_iff.mp (determinant_mem_center hq n hdiag hw) r).pow_right j
  exact ⟨fun a b s he => ⟨s, (h a s).symm.eq.trans (he.trans (h b s).eq)⟩,
    fun r _ => r, fun _ s => s, fun r s => (h r s).symm.eq⟩

variable {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
  (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0)

/-- The standard algebra with the determinant inverted. -/
noncomputable def Algebra : Type _ :=
  letI := oreSet hq n hdiag hw
  OreLocalization (denominators q n) (Base q n)

noncomputable instance : Ring (Algebra hq n hdiag hw) := by
  letI := oreSet hq n hdiag hw
  change Ring (OreLocalization (denominators q n) (Base q n))
  infer_instance

noncomputable instance : _root_.Algebra K (Algebra hq n hdiag hw) := by
  letI := oreSet hq n hdiag hw
  change _root_.Algebra K (OreLocalization (denominators q n) (Base q n))
  infer_instance

/-- The canonical homomorphism into the determinant localization. -/
noncomputable def localizationHom : Base q n →ₐ[K] Algebra hq n hdiag hw := by
  letI := oreSet hq n hdiag hw
  change Base q n →ₐ[K] OreLocalization (denominators q n) (Base q n)
  exact { toRingHom := OreLocalization.numeratorRingHom, commutes' := fun _ => rfl }

/-- The matrix of standard generators in the determinant localization. -/
noncomputable def generators : Matrix (Fin (n+1)) (Fin (n+1)) (Algebra hq n hdiag hw) :=
  (Reflection.generators (standardR q)).map (localizationHom hq n hdiag hw)

theorem generators_satisfy : Reflection.Satisfies (standardR q) (generators hq n hdiag hw) :=
  (Reflection.generators_satisfy (standardR q)).map (localizationHom hq n hdiag hw)

/-- The Newton identity (2.11) in the determinant-localized algebra. -/
theorem quantumNewton1995 {i : ℕ} (hi : 0 < i) (hin : i ≤ n+1) :
    let L := generators hq n hdiag hw
    QuantumNewton q (standardPowerSum1995 q L)
      (standardMinor1995 q n (standardMatrixWord q n L)) i :=
  standardMatrixQuantumNewton1995 hq n (generators hq n hdiag hw)
    (generators_satisfy hq n hdiag hw) hdiag hw hi hin

/-- The characteristic identity (2.17) in the determinant-localized algebra. -/
theorem cayleyHamilton1995 :
    let L := generators hq n hdiag hw
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∑ i ∈ Finset.range (n+2), (-L) ^ i * Matrix.scalar (Fin (n+1)) (σ (n+1-i))) = 0 :=
  standardCayleyHamilton1995 hq n (generators hq n hdiag hw)
    (generators_satisfy hq n hdiag hw) hdiag hw

/-- The normalized determinant of the localized generating matrix is a unit. -/
theorem determinant_generators_isUnit : IsUnit (standardDeterminant1995 q n (generators hq n hdiag hw)) := by
  rw [generators, ← standardDeterminant1995_map_hom q n _ (localizationHom hq n hdiag hw)]
  let _ := oreSet hq n hdiag hw
  let d : denominators q n := ⟨determinant q n, ⟨1, pow_one _⟩⟩
  exact OreLocalization.numerator_isUnit d

/-- After inverting the determinant the generating matrix is invertible. -/
theorem generators_isUnit : IsUnit (generators hq n hdiag hw) :=
  standardMatrix_isUnit_of_det_isUnit hq n _ (generators_satisfy hq n hdiag hw) hdiag hw
    (determinant_generators_isUnit hq n hdiag hw)


variable {A : Type*} [Ring A] [_root_.Algebra K A]

/-- The universal extension of a homomorphism sending the determinant to a unit. -/
noncomputable def extend (f : Base q n →ₐ[K] A) (hf : IsUnit (f (determinant q n))) :
    Algebra hq n hdiag hw →ₐ[K] A := by
  letI := oreSet hq n hdiag hw
  change OreLocalization (denominators q n) (Base q n) →ₐ[K] A
  let g : denominators q n →* A := f.toMonoidHom.comp (denominators q n).subtype
  have hg (s : denominators q n) : IsUnit (g s) := by
    obtain ⟨j, hj⟩ := s.property
    change IsUnit (f (s : Base q n))
    rw [← hj, map_pow]
    exact hf.pow j
  let gu := IsUnit.liftRight g hg
  let F := universalHom f.toRingHom gu (fun s => (IsUnit.coe_liftRight g hg s).symm)
  refine { toRingHom := F, commutes' := ?_ }
  intro k
  change F (numeratorHom (algebraMap K (Base q n) k)) = _
  exact (universalHom_commutes _ _ _).trans (f.commutes k)

@[simp] theorem extend_localizationHom (f : Base q n →ₐ[K] A) (hf : IsUnit (f (determinant q n)))
    (x : Base q n) : extend hq n hdiag hw f hf (localizationHom hq n hdiag hw x) = f x := by
  let _ := oreSet hq n hdiag hw
  exact universalHom_commutes _ _ _

/-- A homomorphism from the localization is determined by its restriction to the standard algebra. -/
theorem extend_unique (f : Base q n →ₐ[K] A) (hf : IsUnit (f (determinant q n)))
    (g : Algebra hq n hdiag hw →ₐ[K] A)
    (h : ∀ x, g (localizationHom hq n hdiag hw x) = f x) : g = extend hq n hdiag hw f hf := by
  let _ := oreSet hq n hdiag hw
  have he : g.toRingHom = (extend hq n hdiag hw f hf).toRingHom :=
    universalHom_unique _ _ _ g.toRingHom h
  apply AlgHom.ext
  intro x
  exact DFunLike.congr_fun he x

/-- The determinant-one quotient is a specialization of the determinant localization. -/
noncomputable def specialize : Algebra hq n hdiag hw →ₐ[K] SpecialLinear.Algebra q n :=
  extend hq n hdiag hw (SpecialLinear.quotientHom q n) <| by
    change IsUnit (SpecialLinear.quotientHom q n (standardDeterminant1995 q n (Reflection.generators _)))
    rw [standardDeterminant1995_map_hom q n _ (SpecialLinear.quotientHom q n)]
    exact (SpecialLinear.determinant_generators q n).symm ▸ isUnit_one

/-- Specialization carries the standard matrix generators to their determinant-one images. -/
theorem specialize_generators :
    (generators hq n hdiag hw).map (specialize hq n hdiag hw) = SpecialLinear.generators q n := by
  ext a b
  simp [generators, specialize, SpecialLinear.generators]

/-- A scalar matrix with a nonzero determinant gives a field-valued representation
of the localization. In particular, the localization is nontrivial. -/
theorem nontrivial : Nontrivial (Algebra hq n hdiag hw) := by
  let c := (-q⁻¹) ^ n
  let L := Matrix.scalar (Fin (n+1)) c⁻¹
  have hc : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hq))
  have hre : Reflection.Satisfies (standardR q) L := standardScalar_satisfies q _ n
  let f := Reflection.lift (standardR q) L hre
  have hf : IsUnit (f (determinant q n)) := by
    change IsUnit (f (standardDeterminant1995 q n (Reflection.generators _)))
    rw [standardDeterminant1995_map_hom q n _ f]
    have hL : (Reflection.generators (standardR q)).map f = L :=
      Matrix.ext (Reflection.lift_generators _ L hre)
    rw [hL]
    change IsUnit (standardDeterminant1995 q n (Matrix.scalar (Fin (n+1)) c⁻¹))
    rw [standardDeterminant1995_scalar hq n c⁻¹ hdiag hw]
    change IsUnit ((q ^ n)⁻¹ * (c⁻¹ * c) ^ (n+1))
    rw [inv_mul_cancel₀ hc, one_pow, mul_one]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hq))
  let F := extend hq n hdiag hw f hf
  apply nontrivial_of_ne (0 : Algebra hq n hdiag hw) 1
  intro h
  exact zero_ne_one (by simpa only [map_zero, map_one] using congrArg F h)

end QuantumCharacteristicIdentities.GeneralLinear
