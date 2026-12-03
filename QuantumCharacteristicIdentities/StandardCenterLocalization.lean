module

public import QuantumCharacteristicIdentities.StandardCenterNormalForm
public import QuantumCharacteristicIdentities.GeneralLinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# The center of the rank-two determinant localization

The determinant of the 1995 normalization is `q⁻¹ σ₂`. Inverting it
therefore adjoins the inverse of the second central generator. Since its
powers act injectively on the universal reflection algebra, a central
fraction has a central numerator.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RankTwo

open Polynomial Reflection OreLocalization
open scoped Polynomial OreLocalization BigOperators

noncomputable section

variable {K A : Type*} [Field K] [Ring A] [_root_.Algebra K A]

/-- The 1995 normalized power sum in rank two is the explicit diagonal trace. -/
theorem rankTwo_powerSum1995 (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A) (i : ℕ) :
    standardPowerSum1995 q L i = sigma₁ q (L ^ i) := by
  rw [(sigma₁_eq_standardTraces q hq (L ^ i)).1]
  change algebraMap K A (q ^ (-1 : ℤ)) * _ = _
  rw [zpow_neg_one, Algebra.smul_def]

/-- Both rank-two polynomials use the same first coefficient. -/
theorem rankTwo_minor1995_one (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (hre : Reflection.Satisfies (braid q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight q i ≠ 0) :
    standardMinor1995 q 1 (standardMatrixWord q 1 L) 1 = sigma₁ q L := by
  have h := standardMatrixQuantumNewton1995 hq 1 L hre hdiag hw (i := 1) (by decide) (by decide)
  have h0 : standardMinor1995 q 1 (standardMatrixWord q 1 L) 0 = 1 := rfl
  simp only [QuantumNewton, Finset.sum_range_one, Nat.sub_zero, h0, mul_one, pow_zero, one_smul,
    pow_one, newtonWeight_one, mul_one, neg_smul, add_neg_eq_zero] at h
  rw [rankTwo_powerSum1995 q hq, pow_one] at h
  exact h.symm

/-- The top minor in the standard tensor construction is the explicit
rank-two coefficient `σ₂`. -/
theorem rankTwo_minor1995_two (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (hre : Reflection.Satisfies (braid q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight q i ≠ 0) :
    standardMinor1995 q 1 (standardMatrixWord q 1 L) 2 = sigma₂ q L := by
  have h := standardMatrixQuantumNewton1995 hq 1 L hre hdiag hw (i := 2) (by decide) (by decide)
  have h0 : standardMinor1995 q 1 (standardMatrixWord q 1 L) 0 = 1 := rfl
  simp only [QuantumNewton, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, h0, mul_one, pow_zero, one_smul, pow_one, neg_smul, neg_sq, one_pow, one_mul,
    show 2 - 1 = 1 by decide, rankTwo_powerSum1995 q hq,
    rankTwo_minor1995_one q hq L hre hdiag hw] at h
  have hweight : newtonWeight q 2 = 1 + (q⁻¹) ^ 2 := by
    simp [newtonWeight, Finset.sum_range_succ]
  have he := newton_two q hq L hre
  rw [← hweight] at he
  have hh : newtonWeight q 2 • standardMinor1995 q 1 (standardMatrixWord q 1 L) 2 =
      newtonWeight q 2 • sigma₂ q L := by
    linear_combination (norm := module) h - he
  have hs := congrArg ((newtonWeight q 2)⁻¹ • · : A → A) hh
  simpa only [smul_smul, inv_mul_cancel₀ (hw 2 (by decide) le_rfl), one_smul] using hs

/-- The determinant inverted in the standard GL₂ construction is `q⁻¹ σ₂`. -/
theorem rankTwo_determinant1995_eq (q : K) (hq : q ≠ 0) (L : Matrix (Fin 2) (Fin 2) A)
    (hre : Reflection.Satisfies (braid q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight q i ≠ 0) :
    standardDeterminant1995 q 1 L = q⁻¹ • sigma₂ q L := by
  rw [standardDeterminant1995, rankTwo_minor1995_two q hq L hre hdiag hw]
  change algebraMap K A (q ^ (-1 : ℤ)) * _ = _
  rw [zpow_neg_one, Algebra.smul_def]

omit [Ring A] [_root_.Algebra K A] in
/-- The concrete characteristic trace and determinant generate the polynomial
center of the rank-two universal reflection equation algebra. -/
theorem rankTwo_center_eq_adjoin (q : Kˣ)
    (hq : ∀ j : ℤ, j ≠ 0 → (q ^ 2) ^ j ≠ 1) :
    Subalgebra.center K (UniversalRankTwo q) = Algebra.adjoin K
      ({sigma₁ (q : K) (generators _), sigma₂ (q : K) (generators _)} : Set (UniversalRankTwo q)) := by
  let t := sigma₁ (q : K) (generators (braid (q : K)))
  let δ := sigma₂ (q : K) (generators (braid (q : K)))
  let S := Algebra.adjoin K ({t, δ} : Set (UniversalRankTwo q))
  have ht : t ∈ S := Algebra.subset_adjoin (by simp)
  have hδ : δ ∈ S := Algebra.subset_adjoin (by simp)
  have hcoeff (p : K[X]) : centerParametersVal q (C p) ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add C, map_add]; exact S.add_mem hp hp'
    | monomial i k =>
      rw [← C_mul_X_pow_eq_monomial, map_mul C, map_mul, map_pow C, map_pow, centerParametersVal_trace]
      change centerParametersVal q (algebraMap K (CenterParameters K) k) * t ^ i ∈ S
      rw [centerParametersVal_algebraMap]
      exact S.mul_mem (S.algebraMap_mem k) (S.pow_mem ht i)
  have hpoly (p : CenterParameters K) : centerParametersVal q p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add]; exact S.add_mem hp hp'
    | monomial i k =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, centerParametersVal_det]
      exact S.mul_mem (hcoeff k) (S.pow_mem hδ i)
  apply le_antisymm
  · intro x hx
    obtain ⟨p, hp⟩ := centerParameters_surjective_of_faithful q hq (freeLaurentRepresentation_injective q) ⟨x, hx⟩
    have hv : centerParametersVal q p = x := congrArg Subtype.val hp
    exact hv ▸ hpoly p
  · apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl | hx
    · exact universal_sigma₁_central (q : K) q.ne_zero
    · have hx' : x = δ := Set.mem_singleton_iff.mp hx
      subst x
      exact universal_sigma₂_central (q : K) q.ne_zero

section OreCenter

variable {S : Submonoid A} [OreSet S]

private theorem oreDiv_eq_of_same_denominator (s : S)
    (hcentral : ∀ (r : A) (u : S), Commute r (u : A))
    (hcancel : ∀ (u : S) {r r' : A}, (u : A) * r = (u : A) * r' → r = r')
    {r r' : A} (h : r /ₒ s = r' /ₒ s) : r = r' := by
  obtain ⟨u, v, h₁, h₂⟩ := oreDiv_eq_iff.mp h
  have hv : (u : A) = v := hcancel s <|
    (hcentral (u : A) s).symm.eq.trans (h₂.trans (hcentral v s).eq)
  subst v
  change (u : A) * r' = (u : A) * r at h₁
  exact (hcancel u h₁).symm

/-- With central cancellable denominators, a fraction is central exactly
when its numerator is central. -/
theorem oreDiv_mem_center_iff (r : A) (s : S)
    (hcentral : ∀ (r : A) (u : S), Commute r (u : A))
    (hcancel : ∀ (u : S) {r r' : A}, (u : A) * r = (u : A) * r' → r = r') :
    r /ₒ s ∈ Subalgebra.center K (OreLocalization S A) ↔ r ∈ Subalgebra.center K A := by
  simp only [Subalgebra.mem_center_iff]
  constructor
  · intro hc a
    have he := hc (a /ₒ (1 : S))
    rw [oreDiv_mul_char a r 1 s a s (hcentral a s).symm.eq, mul_one, mul_div_one] at he
    exact oreDiv_eq_of_same_denominator s hcentral hcancel he
  · intro hr x
    induction x using OreLocalization.ind with
    | _ a t =>
      rw [oreDiv_mul_char a r t s a s (hcentral a s).symm.eq,
        oreDiv_mul_char r a s t r t (hcentral r t).symm.eq, hr]
      have hst : s * t = t * s := Subtype.ext (hcentral (s : A) t).eq
      rw [hst]

end OreCenter

omit [Ring A] [_root_.Algebra K A] in
private theorem sigma₂_mul_cancel (q : Kˣ) {x y : UniversalRankTwo q} :
    sigma₂ (q : K) (generators _) * x = sigma₂ (q : K) (generators _) * y → x = y := by
  intro he
  apply freeLaurentRepresentation_injective q
  have h := congrArg (freeLaurentRepresentation q) he
  simp only [map_mul, freeLaurentRepresentation, laurentRepresentation_det] at h
  apply SkewMonoidAlgebra.ext
  intro i
  have hf := congrArg (fun z : DilatedLaurent (laurentQ (B := CenterParameters K) q) => z.coeff i) h
  let p : DilatedCoefficients (laurentQ (B := CenterParameters K) q) := C X
  change (SkewMonoidAlgebra.single (1 : Multiplicative ℤ) p * freeLaurentRepresentation q x).coeff i =
    (SkewMonoidAlgebra.single (1 : Multiplicative ℤ) p * freeLaurentRepresentation q y).coeff i at hf
  rw [SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_single_one_mul] at hf
  have hn : (show DilatedCoefficients (laurentQ (B := CenterParameters K) q) from C (X : CenterParameters K)) ≠ 0 :=
    C_ne_zero.mpr X_ne_zero
  exact mul_left_cancel₀ hn hf

omit [Ring A] [_root_.Algebra K A] in
private theorem rankTwo_determinant_mul_cancel (q : Kˣ)
    (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight (q : K) i ≠ 0)
    {x y : UniversalRankTwo q} :
    GeneralLinear.determinant (q : K) 1 * x = GeneralLinear.determinant (q : K) 1 * y → x = y := by
  have hd : GeneralLinear.determinant (q : K) 1 = (q : K)⁻¹ • sigma₂ (q : K) (generators _) :=
    rankTwo_determinant1995_eq (q : K) q.ne_zero _ (generators_satisfy _) hdiag hw
  intro h
  rw [hd, smul_mul_assoc, smul_mul_assoc] at h
  have hs := congrArg (((q : K) • ·) : UniversalRankTwo q → UniversalRankTwo q) h
  apply sigma₂_mul_cancel q
  simpa only [smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul] using hs

omit [Ring A] [_root_.Algebra K A] in
private theorem rankTwo_denominator_mul_cancel (q : Kˣ)
    (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight (q : K) i ≠ 0)
    (s : GeneralLinear.denominators (q : K) 1) {a b : UniversalRankTwo q}
    (he : (s : UniversalRankTwo q) * a = (s : UniversalRankTwo q) * b) : a = b := by
  obtain ⟨j, hj⟩ := s.property
  rw [← hj] at he
  change GeneralLinear.determinant (q : K) 1 ^ j * a = GeneralLinear.determinant (q : K) 1 ^ j * b at he
  clear hj s
  induction j with
  | zero => simpa only [pow_zero, one_mul] using he
  | succ j ih =>
    rw [pow_succ', mul_assoc, mul_assoc] at he
    exact ih (rankTwo_determinant_mul_cancel q hdiag hw he)

omit [Ring A] [_root_.Algebra K A] in
/-- The inverse of the normalized determinant in the rank-two localization. -/
def rankTwo_localizedDetInverse (q : Kˣ) (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight (q : K) i ≠ 0) :
    GeneralLinear.Algebra q.ne_zero 1 hdiag hw := by
  letI := GeneralLinear.oreSet q.ne_zero 1 hdiag hw
  exact (1 : GeneralLinear.Base (q : K) 1) /ₒ
    (⟨GeneralLinear.determinant (q : K) 1, Submonoid.mem_powers _⟩ : GeneralLinear.denominators (q : K) 1)

omit [Ring A] [_root_.Algebra K A] in
/-- The canonical inverse really inverts the determinant of the localized
matrix in the 1995 normalization. -/
theorem rankTwo_localizedDetInverse_spec (q : Kˣ) (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight (q : K) i ≠ 0) :
    let d := GeneralLinear.localizationHom q.ne_zero 1 hdiag hw (GeneralLinear.determinant (q : K) 1)
    let e := rankTwo_localizedDetInverse q hdiag hw
    d * e = 1 ∧ e * d = 1 := by
  let _ := GeneralLinear.oreSet q.ne_zero 1 hdiag hw
  let d : GeneralLinear.denominators (q : K) 1 := ⟨GeneralLinear.determinant (q : K) 1, Submonoid.mem_powers _⟩
  exact ⟨(OreLocalization.numeratorUnit d).val_inv, (OreLocalization.numeratorUnit d).inv_val⟩

set_option maxHeartbeats 1000000 in
omit [Ring A] [_root_.Algebra K A] in
/-- In the actual determinant Ore localization, the center is generated by
both characteristic coefficients and the inverse of the normalized determinant. -/
theorem rankTwo_localizedCenter_eq_adjoin (q : Kˣ)
    (hq : ∀ j : ℤ, j ≠ 0 → (q ^ 2) ^ j ≠ 1)
    (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ 2 → newtonWeight (q : K) i ≠ 0) :
    let f := GeneralLinear.localizationHom q.ne_zero 1 hdiag hw
    Subalgebra.center K (GeneralLinear.Algebra q.ne_zero 1 hdiag hw) = Algebra.adjoin K
      ({f (sigma₁ (q : K) (generators _)), f (sigma₂ (q : K) (generators _)),
        rankTwo_localizedDetInverse q hdiag hw} : Set (GeneralLinear.Algebra q.ne_zero 1 hdiag hw)) := by
  let S := GeneralLinear.denominators (q : K) 1
  let _ := GeneralLinear.oreSet q.ne_zero 1 hdiag hw
  let R := UniversalRankTwo q
  let L := GeneralLinear.Algebra q.ne_zero 1 hdiag hw
  let f : R →ₐ[K] L := GeneralLinear.localizationHom q.ne_zero 1 hdiag hw
  let t : R := sigma₁ (q : K) (generators _)
  let δ : R := sigma₂ (q : K) (generators _)
  let d : S := ⟨GeneralLinear.determinant (q : K) 1, Submonoid.mem_powers _⟩
  let e : L := rankTwo_localizedDetInverse q hdiag hw
  let Z := Algebra.adjoin K ({f t, f δ, e} : Set L)
  change Subalgebra.center K L = Z
  have hcentral (a : R) (s : S) : Commute a (s : R) := by
    obtain ⟨j, hj⟩ := s.property
    rw [← hj]
    exact (show Commute a (GeneralLinear.determinant (q : K) 1) from
      Subalgebra.mem_center_iff.mp (GeneralLinear.determinant_mem_center q.ne_zero 1 hdiag hw) a).pow_right j
  have hcancel (s : S) {a b : R} (he : (s : R) * a = (s : R) * b) : a = b :=
    rankTwo_denominator_mul_cancel q hdiag hw s he
  have hcentral' (a : R) (s : S) :
      a /ₒ s ∈ Subalgebra.center K L ↔ a ∈ Subalgebra.center K R :=
    oreDiv_mem_center_iff a s hcentral hcancel
  apply le_antisymm
  · intro x hx
    induction x using OreLocalization.ind with
    | _ a s =>
      have ha := (hcentral' a s).mp hx
      have hs : ∃ j : ℕ, d ^ j = s := by
        obtain ⟨j, hj⟩ := s.property
        exact ⟨j, Subtype.ext hj⟩
      obtain ⟨j, rfl⟩ := hs
      have hfa : f a ∈ Z := by
        have hfmap : (Subalgebra.center K R).map f ≤ Z := by
          rw [rankTwo_center_eq_adjoin q hq, AlgHom.map_adjoin]
          apply Algebra.adjoin_le
          rintro z ⟨w, hw', rfl⟩
          rcases hw' with rfl | hw'
          · change f t ∈ Z
            exact Algebra.subset_adjoin (by simp)
          · have he' : w = δ := Set.mem_singleton_iff.mp hw'
            rw [he']
            exact Algebra.subset_adjoin (by simp)
        exact hfmap (Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩)
      have hfe : e ∈ Z := Algebra.subset_adjoin (by simp)
      have hOre : ((1 : R) /ₒ d : OreLocalization S R) ^ j * (a /ₒ (1 : S)) = a /ₒ d ^ j := by
        rw [oreDiv_pow 1 d j (Commute.one_left _), one_pow, mul_div_one, one_mul]
      have hprod : e ^ j * f a = (show L from a /ₒ d ^ j) := hOre
      exact (congrArg (fun y : L => y ∈ Z) hprod).mp (Z.mul_mem (Z.pow_mem hfe j) hfa)
  · apply Algebra.adjoin_le
    intro x hx
    rcases hx with rfl | hx
    · exact (hcentral' t 1).mpr (universal_sigma₁_central (q : K) q.ne_zero)
    · rcases hx with rfl | hx
      · exact (hcentral' δ 1).mpr (universal_sigma₂_central (q : K) q.ne_zero)
      · have he' : x = e := Set.mem_singleton_iff.mp hx
        subst x
        exact (hcentral' 1 d).mpr (Subalgebra.center K R).one_mem

end

end QuantumCharacteristicIdentities.RankTwo
