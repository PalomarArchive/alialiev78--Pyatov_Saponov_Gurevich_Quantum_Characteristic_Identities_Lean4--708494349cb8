module

public import QuantumCharacteristicIdentities.StandardCenterTorus
public import Mathlib.RingTheory.OreLocalization.Ring

/-! # Inverting the first diagonal entry

Normality of the first diagonal generator supplies both left Ore
conditions for its powers. The associated diagonal conjugation agrees
with conjugation by the image of that generator in the localization.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardCenterTorus

open OreLocalization

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

/-- The one-coordinate diagonal action iterated as an algebra homomorphism. -/
def anchorIterate (m : I) (q : Kˣ) :
    ℕ → Reflection.Algebra (standardR (ι := I) (q : K)) →ₐ[K]
      Reflection.Algebra (standardR (ι := I) (q : K))
  | 0 => AlgHom.id _ _
  | n + 1 => (torusHom (anchorWeights m q) (q : K)).comp (anchorIterate m q n)

@[simp] theorem anchorIterate_firstDiagonal (m : I) (q : Kˣ) (n : ℕ) :
    anchorIterate m q n (firstDiagonal m (q : K)) = firstDiagonal m (q : K) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anchorIterate, AlgHom.comp_apply, ih, firstDiagonal, torusHom_generators]
    simp

/-- The powers of the first diagonal entry intertwine the iterated action. -/
theorem firstDiagonal_pow_intertwines (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    (n : ℕ) (z : Reflection.Algebra (standardR (ι := I) (q : K))) :
    firstDiagonal m (q : K) ^ n * z =
      anchorIterate m q n z * firstDiagonal m (q : K) ^ n := by
  induction n with
  | zero => simp [anchorIterate]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, firstDiagonal_intertwines m hm q,
      mul_assoc, anchorIterate, AlgHom.comp_apply]

/-- Powers of the first diagonal generator satisfy the left Ore
conditions without any cancellability hypothesis. -/
@[instance_reducible] noncomputable def firstDiagonalOreSet (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) :
    OreSet (Submonoid.powers (firstDiagonal m (q : K))) := by
  classical
  let a := firstDiagonal m (q : K)
  change OreSet (Submonoid.powers a)
  have hp (s : Submonoid.powers a) : a ^ Submonoid.log s = (s : _) :=
    congrArg Subtype.val (Submonoid.pow_log_eq_self s)
  refine ⟨?_, fun z s => anchorIterate m q (Submonoid.log s) z, fun _ s => s, ?_⟩
  · intro x y s hxy
    refine ⟨s, ?_⟩
    have h := congrArg (anchorIterate m q (Submonoid.log s)) hxy
    have hf : anchorIterate m q (Submonoid.log s) (s : _) = s := by
      rw [← hp s, map_pow, anchorIterate_firstDiagonal]
    rw [map_mul, map_mul, hf] at h
    rw [← hp s]
    change firstDiagonal m (q : K) ^ Submonoid.log s * x =
      firstDiagonal m (q : K) ^ Submonoid.log s * y
    rw [firstDiagonal_pow_intertwines m hm q _ x, firstDiagonal_pow_intertwines m hm q _ y]
    simpa only [← hp s] using h
  · intro z s
    simpa only [← hp s] using firstDiagonal_pow_intertwines m hm q (Submonoid.log s) z

/-- Left Ore localization at the first diagonal generator. -/
noncomputable def FirstDiagonalLocalization (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) : Type _ :=
  letI := firstDiagonalOreSet m hm q
  OreLocalization (Submonoid.powers (firstDiagonal m (q : K)))
    (Reflection.Algebra (standardR (ι := I) (q : K)))

noncomputable instance (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) :
    Ring (FirstDiagonalLocalization m hm q) := by
  letI := firstDiagonalOreSet m hm q
  change Ring (OreLocalization (Submonoid.powers (firstDiagonal m (q : K))) _)
  infer_instance

noncomputable instance (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) :
    Algebra K (FirstDiagonalLocalization m hm q) := by
  letI := firstDiagonalOreSet m hm q
  change Algebra K (OreLocalization (Submonoid.powers (firstDiagonal m (q : K))) _)
  infer_instance

/-- The universal numerator map into the first-diagonal localization. -/
noncomputable def firstDiagonalLocalizationHom (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) :
    Reflection.Algebra (standardR (ι := I) (q : K)) →ₐ[K] FirstDiagonalLocalization m hm q := by
  letI := firstDiagonalOreSet m hm q
  change Reflection.Algebra (standardR (ι := I) (q : K)) →ₐ[K]
    OreLocalization (Submonoid.powers (firstDiagonal m (q : K))) _
  exact { toRingHom := OreLocalization.numeratorRingHom, commutes' := fun _ => rfl }

/-- The image of the first diagonal generator is invertible. -/
theorem firstDiagonalLocalizationHom_isUnit (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) :
    IsUnit (firstDiagonalLocalizationHom m hm q (firstDiagonal m (q : K))) := by
  let _ := firstDiagonalOreSet m hm q
  exact OreLocalization.numerator_isUnit (S := Submonoid.powers (firstDiagonal m (q : K)))
    ⟨_, Submonoid.mem_powers _⟩

/-- The two images of any central element, before and after the one-coordinate
conjugation, coincide in the first-diagonal localization. -/
theorem firstDiagonalLocalizationHom_center_fixed (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ)
    {z : Reflection.Algebra (standardR (ι := I) (q : K))}
    (hz : z ∈ Subalgebra.center K _) :
    firstDiagonalLocalizationHom m hm q (torusHom (anchorWeights m q) (q : K) z) =
      firstDiagonalLocalizationHom m hm q z :=
  map_center_fixed_of_firstDiagonal_isUnit m hm q (firstDiagonalLocalizationHom m hm q)
    (firstDiagonalLocalizationHom_isUnit m hm q) hz

/-- The representation taking the universal matrix to the identity matrix. -/
def identityRepresentation (q : K) :
    Reflection.Algebra (standardR (ι := I) q) →ₐ[K] K :=
  Reflection.lift (standardR q) (1 : Matrix I I K) (by
    have h : Reflection.firstLeg (1 : Matrix I I K) = 1 := by
      apply Matrix.ext
      intro i j
      by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
        simp [Reflection.firstLeg, Matrix.one_apply, Prod.ext_iff, h₁, h₂]
    simp [Reflection.Satisfies, Reflection.relationLeft, Reflection.relationRight, h])

@[simp] theorem identityRepresentation_firstDiagonal (m : I) (q : K) :
    identityRepresentation (I := I) q (firstDiagonal m q) = 1 := by
  simp [identityRepresentation, firstDiagonal]

/-- No power of the first diagonal generator vanishes. -/
theorem firstDiagonal_pow_ne_zero (m : I) (q : K) (n : ℕ) :
    firstDiagonal m q ^ n ≠ 0 := by
  intro h
  have he := congrArg (identityRepresentation (I := I) q) h
  rw [map_pow, identityRepresentation_firstDiagonal, one_pow, map_zero] at he
  exact one_ne_zero he

/-- Localizing the first diagonal entry yields a nontrivial algebra. -/
theorem firstDiagonalLocalization_nontrivial (m : I) (hm : ∀ i, m ≤ i) (q : Kˣ) :
    Nontrivial (FirstDiagonalLocalization m hm q) := by
  let _ := firstDiagonalOreSet m hm q
  change Nontrivial (OreLocalization (Submonoid.powers (firstDiagonal m (q : K))) _)
  apply OreLocalization.nontrivial_iff.mpr
  rintro ⟨n, hn⟩
  exact firstDiagonal_pow_ne_zero m (q : K) n hn

end QuantumCharacteristicIdentities.StandardCenterTorus
