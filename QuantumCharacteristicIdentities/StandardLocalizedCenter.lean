module

public import QuantumCharacteristicIdentities.StandardCenterLocalization
public import QuantumCharacteristicIdentities.StandardPBWDomain

/-! # The center after inverting the normalized determinant -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped OreLocalization
open OreLocalization

noncomputable section

variable {K : Type*} [Field K]

/-- The inverse of the normalized determinant in the standard localization. -/
def standardLocalizedDetInverse (q : Kˣ) (n : ℕ) (hd : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (q : K) k ≠ 0) :
    GeneralLinear.Algebra q.ne_zero n hd hw := by
  let _ := GeneralLinear.oreSet q.ne_zero n hd hw
  exact (1 : GeneralLinear.Base (q : K) n) /ₒ
    (⟨GeneralLinear.determinant (q : K) n, Submonoid.mem_powers _⟩ :
      GeneralLinear.denominators (q : K) n)

/-- For a regular determinant, generators of the original center and the
inverse determinant generate the center of the standard localization. -/
theorem standardLocalizedCenter_eq_adjoin_of_center_eq_adjoin (q : Kˣ) (n : ℕ)
    (hd : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (q : K) k ≠ 0)
    (hdet : Function.Injective (GeneralLinear.determinant (q : K) n * ·))
    (s : Set (GeneralLinear.Base (q : K) n))
    (hcenter : Subalgebra.center K (GeneralLinear.Base (q : K) n) = Algebra.adjoin K s) :
    let f := GeneralLinear.localizationHom q.ne_zero n hd hw
    Subalgebra.center K (GeneralLinear.Algebra q.ne_zero n hd hw) =
      Algebra.adjoin K (f '' s ∪ {standardLocalizedDetInverse q n hd hw}) := by
  let S := GeneralLinear.denominators (q : K) n
  let _ := GeneralLinear.oreSet q.ne_zero n hd hw
  let A := GeneralLinear.Base (q : K) n
  let B := GeneralLinear.Algebra q.ne_zero n hd hw
  let f : A →ₐ[K] B := GeneralLinear.localizationHom q.ne_zero n hd hw
  let d : S := ⟨GeneralLinear.determinant (q : K) n, Submonoid.mem_powers _⟩
  let e := standardLocalizedDetInverse q n hd hw
  let Z := Algebra.adjoin K (f '' s ∪ {e})
  change Subalgebra.center K B = Z
  have hcentral (a : A) (r : S) : Commute a (r : A) := by
    obtain ⟨j, hj⟩ := r.property
    rw [← hj]
    exact (show Commute a (GeneralLinear.determinant (q : K) n) from
      Subalgebra.mem_center_iff.mp (GeneralLinear.determinant_mem_center q.ne_zero n hd hw) a).pow_right j
  have hcancel (r : S) {a b : A} (h : (r : A) * a = (r : A) * b) : a = b := by
    obtain ⟨j, hj⟩ := r.property
    rw [← hj] at h
    clear hj r
    induction j with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ j ih =>
      change (GeneralLinear.determinant (q : K) n) ^ (j + 1) * a =
        (GeneralLinear.determinant (q : K) n) ^ (j + 1) * b at h
      rw [pow_succ', mul_assoc, mul_assoc] at h
      exact ih (hdet h)
  have hfrac (a : A) (r : S) : (a /ₒ r : B) ∈ Subalgebra.center K B ↔ a ∈ Subalgebra.center K A :=
    RankTwo.oreDiv_mem_center_iff a r hcentral hcancel
  apply le_antisymm
  · intro x hx
    induction x using OreLocalization.ind with
    | _ a r =>
      have ha := (hfrac a r).mp hx
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, d ^ j = r := by
        obtain ⟨j, hj⟩ := r.property
        exact ⟨j, Subtype.ext hj⟩
      have hfmap : (Subalgebra.center K A).map f ≤ Z := by
        rw [hcenter, AlgHom.map_adjoin]
        exact Algebra.adjoin_mono Set.subset_union_left
      have hfa : f a ∈ Z := hfmap (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)
      have he : e ∈ Z := Algebra.subset_adjoin (Or.inr rfl)
      have hprod : e ^ j * f a = (a /ₒ d ^ j : B) := by
        change ((1 : A) /ₒ d : OreLocalization S A) ^ j * (a /ₒ (1 : S)) = a /ₒ d ^ j
        rw [oreDiv_pow 1 d j (Commute.one_left _), one_pow, mul_div_one, one_mul]
      exact hprod ▸ Z.mul_mem (Z.pow_mem he j) hfa
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · rcases hx with ⟨a, ha, rfl⟩
      apply (hfrac a 1).mpr
      rw [hcenter]
      exact Algebra.subset_adjoin ha
    · have he : x = e := hx
      rw [he]
      exact (hfrac 1 d).mpr (Subalgebra.center K A).one_mem

/-- A description of the affine center gives the center after determinant
inversion at every parameter of infinite multiplicative order. -/
theorem standardLocalizedCenter_eq_adjoin_of_not_root_of_unity [CharZero K]
    (q : Kˣ) (n : ℕ) (horder : ∀ k : ℕ, 0 < k → (q : K) ^ k ≠ 1)
    (hcenter : Subalgebra.center K (GeneralLinear.Base (q : K) n) =
      Algebra.adjoin K (degreeValues (universalStandardMinor (q : K) n) (n + 1))) :
    let hd := StandardPBW.standardParameter_diag_ne_zero_of_not_root_of_unity q horder
    let hw := fun _k hk _ => newtonWeight_ne_zero_of_not_root_of_unity (q : K) q.ne_zero horder hk
    let f := GeneralLinear.localizationHom q.ne_zero n hd hw
    Subalgebra.center K (GeneralLinear.Algebra q.ne_zero n hd hw) =
      Algebra.adjoin K (f '' degreeValues (universalStandardMinor (q : K) n) (n + 1) ∪
        {standardLocalizedDetInverse q n hd hw}) :=
  standardLocalizedCenter_eq_adjoin_of_center_eq_adjoin q n _ _
    (StandardPBW.standardDeterminant_regular_of_not_root_of_unity q n horder) _ hcenter

end

end QuantumCharacteristicIdentities
