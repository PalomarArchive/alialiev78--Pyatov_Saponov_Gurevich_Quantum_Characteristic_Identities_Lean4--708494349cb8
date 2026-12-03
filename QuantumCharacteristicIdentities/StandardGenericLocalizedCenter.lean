module

public import QuantumCharacteristicIdentities.StandardGenericCenter
public import QuantumCharacteristicIdentities.StandardCenterLocalization

/-! # The generic center with the normalized determinant inverted -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped OreLocalization LaurentPolynomial
open OreLocalization

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

local notation "F" => StandardGenericField K
local notation "h₀" => Units.ne_zero (standardGenericParameter K)
local notation "q₀" => (standardGenericParameter K : F)
local notation "hδ" => standardGenericParameter_diag_ne_zero (K := K)
local notation "hw" => (fun k hk _ => standardGenericParameter_newtonWeight_ne_zero (K := K) k hk)

/-- The inverse of the normalized determinant in the generic standard localization. -/
def standardGenericLocalizedDetInverse (n : ℕ) : GeneralLinear.Algebra h₀ n hδ hw := by
  let _ := GeneralLinear.oreSet h₀ n hδ hw
  exact (1 : GeneralLinear.Base q₀ n) /ₒ
    (⟨GeneralLinear.determinant q₀ n, Submonoid.mem_powers _⟩ : GeneralLinear.denominators q₀ n)

/-- At the generic parameter the determinant localization has center generated
by the characteristic coefficients and the inverse normalized determinant. -/
theorem standardGeneric_localizedCenter_eq_adjoin (n : ℕ) :
    let f := GeneralLinear.localizationHom h₀ n hδ hw
    Subalgebra.center F (GeneralLinear.Algebra h₀ n hδ hw) =
      Algebra.adjoin F (f '' degreeValues (universalStandardMinor q₀ n) (n + 1) ∪
        {standardGenericLocalizedDetInverse (K := K) n}) := by
  let S := GeneralLinear.denominators q₀ n
  let _ := GeneralLinear.oreSet h₀ n hδ hw
  let A := GeneralLinear.Base q₀ n
  let B := GeneralLinear.Algebra h₀ n hδ hw
  let f : A →ₐ[F] B := GeneralLinear.localizationHom h₀ n hδ hw
  let d : S := ⟨GeneralLinear.determinant q₀ n, Submonoid.mem_powers _⟩
  let e := standardGenericLocalizedDetInverse (K := K) n
  let s := degreeValues (universalStandardMinor q₀ n) (n + 1)
  let Z := Algebra.adjoin F (f '' s ∪ {e})
  change Subalgebra.center F B = Z
  have hcentral (a : A) (r : S) : Commute a (r : A) := by
    obtain ⟨j, hj⟩ := r.property
    rw [← hj]
    exact (show Commute a (GeneralLinear.determinant q₀ n) from
      Subalgebra.mem_center_iff.mp (GeneralLinear.determinant_mem_center h₀ n hδ hw) a).pow_right j
  have hcancel (r : S) {a b : A} (h : (r : A) * a = (r : A) * b) : a = b := by
    obtain ⟨j, hj⟩ := r.property
    rw [← hj] at h
    clear hj r
    induction j with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ j ih =>
      change (GeneralLinear.determinant q₀ n) ^ (j + 1) * a =
        (GeneralLinear.determinant q₀ n) ^ (j + 1) * b at h
      rw [pow_succ', mul_assoc, mul_assoc] at h
      exact ih (standardGenericDeterminant_regular n h)
  have hfrac (a : A) (r : S) : (a /ₒ r : B) ∈ Subalgebra.center F B ↔ a ∈ Subalgebra.center F A :=
    RankTwo.oreDiv_mem_center_iff a r hcentral hcancel
  apply le_antisymm
  · intro x hx
    induction x using OreLocalization.ind with
    | _ a r =>
      have ha := (hfrac a r).mp hx
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, d ^ j = r := by
        obtain ⟨j, hj⟩ := r.property
        exact ⟨j, Subtype.ext hj⟩
      have hfmap : (Subalgebra.center F A).map f ≤ Z := by
        rw [show Subalgebra.center F A = Algebra.adjoin F s from standardGeneric_center_eq_adjoin_minors n,
          AlgHom.map_adjoin]
        exact Algebra.adjoin_mono Set.subset_union_left
      have hfa : f a ∈ Z := hfmap (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)
      have he : e ∈ Z := Algebra.subset_adjoin (Or.inr rfl)
      have hprod : e ^ j * f a = (a /ₒ d ^ j : B) := by
        change ((1 : A) /ₒ d : OreLocalization S A) ^ j * (a /ₒ (1 : S)) = a /ₒ d ^ j
        rw [oreDiv_pow 1 d j (Commute.one_left _), one_pow, mul_div_one, one_mul]
      exact hprod ▸ Z.mul_mem (Z.pow_mem he j) hfa
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · rcases hx with ⟨a, ⟨k, hk, hkn, rfl⟩, rfl⟩
      exact (hfrac _ 1).mpr (standardMinors1995_mem_center h₀ n hδ hw hkn)
    · have he : x = e := hx
      rw [he]
      exact (hfrac 1 d).mpr (Subalgebra.center F A).one_mem

end

end QuantumCharacteristicIdentities
