module

public import QuantumCharacteristicIdentities.StandardCenterSpecialization
public import QuantumCharacteristicIdentities.StandardCenterRankOne
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div

/-! # Independence of standard central coefficients from determinant regularity -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators Polynomial

noncomputable section

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- If the generating matrix has a zero row, its top characteristic
coefficient vanishes. This follows by reading that diagonal entry of
the characteristic identity. -/
theorem standardTopMinor_eq_zero_of_zero_row {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (hre : Reflection.Satisfies (standardR q) L)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    (row : Fin (n + 1)) (hrow : ∀ j, L row j = 0) :
    standardMinor1995 q n (standardMatrixWord q n L) (n + 1) = 0 := by
  let σ := standardMinor1995 q n (standardMatrixWord q n L)
  have hpower (k : ℕ) (j : Fin (n + 1)) : ((-L) ^ (k + 1)) row j = 0 := by
    rw [pow_succ', Matrix.mul_apply]
    simp [hrow]
  have h := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) A => M row row)
    (standardCayleyHamilton1995 hq n L hre hdiag hw)
  change (∑ i ∈ Finset.range (n + 2),
    (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) row row = 0 at h
  rw [Matrix.sum_apply, Finset.sum_eq_single 0] at h
  · simpa [Matrix.scalar_apply] using h
  · intro k _ hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Matrix.mul_apply]
    simp [hpower]
  · simp

namespace StandardCorner

/-- Under the quotient deleting the first row and column, the largest
characteristic minor becomes zero. -/
theorem specialize_topMinor {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ 1 + (n + 1) → newtonWeight q k ≠ 0) :
    specialize q 1 (n + 1) (standardMinor1995 q (1 + n)
      (standardMatrixWord q (1 + n) (Reflection.generators (standardR q))) (1 + (n + 1))) = 0 := by
  let M := Reflection.generators (standardR (ι := Fin (n + 1)) q)
  let E := tailEmbedding 1 (n + 1)
  have hmap : (Reflection.generators (standardR (ι := Fin (1 + (n + 1))) q)).map
      (specialize q 1 (n + 1)) = pad E.toEmbedding M :=
    Matrix.ext (specialize_generators q 1 (n + 1))
  rw [standardMinor1995_map_hom, hmap]
  have hout : (0 : Fin (1 + (n + 1))) ∉ Set.range E.toEmbedding := by
    rintro ⟨j, hj⟩
    have hj' := congrArg Fin.val hj
    change 1 + j.val = 0 at hj'
    omega
  exact standardTopMinor_eq_zero_of_zero_row hq (1 + n) _
    (pad_satisfies E q M (Reflection.generators_satisfy _) (lt_tailEmbedding_of_not_mem 1 (n + 1)))
    hdiag hw 0 (fun j => pad_apply_row _ _ _ _ hout)

end StandardCorner

/-- The universal standard minor of specified degree. -/
abbrev universalStandardMinor (q : K) (n k : ℕ) :
    Reflection.Algebra (standardR (ι := Fin (n + 1)) q) :=
  standardMinor1995 q n (standardMatrixWord q n (Reflection.generators (standardR q))) k

/-- The polynomial variable `j` evaluates to the central coefficient of
degree `n+1-j`. The descending order singles out the top coefficient at
index zero for the rank induction. -/
def standardMinorParameters {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] Subalgebra.center K
      (Reflection.Algebra (standardR (ι := Fin (n + 1)) q)) :=
  MvPolynomial.aeval fun j =>
    ⟨universalStandardMinor q n (n + 1 - j.val),
      standardMinors1995_mem_center hq n hdiag hw (Nat.sub_le ..)⟩

@[simp]
theorem standardMinorParameters_X {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0) (j : Fin (n + 1)) :
    (standardMinorParameters hq n hdiag hw (MvPolynomial.X j)).val =
      universalStandardMinor q n (n + 1 - j.val) := by
  rw [standardMinorParameters, MvPolynomial.aeval_X]

/-- Evaluation at an element that is regular for left multiplication
is injective if one can specialize that element to zero and preserve all
the coefficient information. -/
theorem polynomial_eval_injective_of_regular_specialization
    {R C D : Type*} [CommRing R] [Nontrivial R] [CommSemiring C] [Semiring D]
    (f : R →+* C) (g : C →+* D) (x : C) (hcoeff : Function.Injective (g.comp f))
    (hregular : Function.Injective (x * ·)) (hx : g x = 0) :
    Function.Injective (Polynomial.eval₂RingHom f x) := by
  let F := Polynomial.eval₂RingHom f x
  apply (injective_iff_map_eq_zero F).mpr
  intro p hp
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | h k ih =>
    by_contra hne
    have hcf := congrArg g hp
    change g (p.eval₂ f x) = g 0 at hcf
    rw [Polynomial.hom_eval₂, hx, Polynomial.eval₂_at_zero, map_zero g] at hcf
    have hc : p.coeff 0 = 0 := hcoeff (hcf.trans (map_zero (g.comp f)).symm)
    obtain ⟨r, rfl⟩ := Polynomial.X_dvd_iff.mpr hc
    have hr : r ≠ 0 := by
      intro hr
      exact hne (by rw [hr, mul_zero])
    have hrk : r.natDegree < k := by
      rw [← hd, Polynomial.natDegree_X_mul hr]
      omega
    have hFr : F r = 0 := by
      apply hregular
      simpa [F] using hp
    exact hr (ih r.natDegree hrk r hFr rfl)

/-- The standard statement in rank one follows from the polynomial
presentation of the entire reflection algebra. -/
theorem standardMinorParameters_rankOne_injective {q : K} (hq : q ≠ 0)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ 1 → newtonWeight q k ≠ 0) :
    Function.Injective (standardMinorParameters hq 0 hdiag hw) := by
  let F := standardMinorParameters hq 0 hdiag hw
  let G := (RankOne.polynomialEquiv q).toAlgHom.comp ((Subalgebra.center K _).val.comp F)
  let E := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have hG : G = E.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [Fin.eq_zero j]
    change RankOne.polynomialEquiv q (F (MvPolynomial.X 0)).val = E (MvPolynomial.X 0)
    have hF : (F (MvPolynomial.X 0)).val = universalStandardMinor q 0 1 := by simp [F]
    rw [hF]
    change RankOne.polynomialEquiv q (standardMinor1995 q 0
      (standardMatrixWord q 0 (Reflection.generators (standardR q))) 1) = _
    rw [RankOne.polynomialEquiv_minor1995_one]
    simp [E, MvPolynomial.uniqueAlgEquiv_apply]
  intro p r he
  apply E.injective
  change E.toAlgHom p = E.toAlgHom r
  rw [← hG]
  exact congrArg (fun a => RankOne.polynomialEquiv q a.val) he

/-- Induction step. Independence in the smaller standard rank and
regularity of the top coefficient imply independence in the larger rank. -/
theorem standardMinorParameters_injective_step {q : K} (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ 1 + (n + 1) → newtonWeight q k ≠ 0)
    (hw₀ : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    (hsmall : Function.Injective (standardMinorParameters hq n hdiag hw₀))
    (hregular : Function.Injective (universalStandardMinor q (1 + n) (1 + (n + 1)) * ·)) :
    Function.Injective (standardMinorParameters hq (1 + n) hdiag hw) := by
  let F := standardMinorParameters hq (1 + n) hdiag hw
  let x := F (MvPolynomial.X 0)
  let e : Fin (1 + n + 1) ≃ Fin (n + 1 + 1) := finCongr (by omega)
  let g := StandardCorner.specializeCenter q 1 (n + 1)
  let f : MvPolynomial (Fin (n + 1)) K →ₐ[K] _ :=
    MvPolynomial.aeval fun j => F (MvPolynomial.X (e.symm j.succ))
  have hxval : x.val = universalStandardMinor q (1 + n) (1 + (n + 1)) := by
    dsimp only [x, F]
    rw [standardMinorParameters_X, Fin.val_zero, Nat.sub_zero]
    exact congrArg (universalStandardMinor q (1 + n)) (Nat.add_assoc 1 n 1)
  have hx : g x = 0 := by
    apply Subtype.ext
    change StandardCorner.specialize q 1 (n + 1) x.val = 0
    rw [hxval]
    exact StandardCorner.specialize_topMinor hq n hdiag hw
  have hxreg : Function.Injective (x * ·) := by
    intro a b hab
    apply Subtype.ext
    apply hregular
    simpa only [Subalgebra.coe_mul, hxval] using congrArg Subtype.val hab
  have hf : g.comp f = standardMinorParameters hq n hdiag hw₀ := by
    apply MvPolynomial.algHom_ext
    intro j
    apply Subtype.ext
    change StandardCorner.specialize q 1 (n + 1) (f (MvPolynomial.X j)).val =
      (standardMinorParameters hq n hdiag hw₀ (MvPolynomial.X j)).val
    simp only [f, MvPolynomial.aeval_X, F, standardMinorParameters_X]
    have hidx : (1 + n + 1) - (e.symm j.succ).val = n + 1 - j.val := by
      change (1 + n + 1) - (j.val + 1) = n + 1 - j.val
      omega
    rw [hidx]
    exact StandardCorner.specialize_minor hq 1 n hdiag hw (Nat.sub_le ..)
  let E := (MvPolynomial.renameEquiv K e).trans (MvPolynomial.finSuccEquiv K (n + 1))
  let H := Polynomial.eval₂AlgHom f x (fun _ => Commute.all _ _)
  have hH : H.comp E.toAlgHom = F := by
    apply MvPolynomial.algHom_ext
    intro j
    change H (E (MvPolynomial.X j)) = F (MvPolynomial.X j)
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    cases hej : e j using Fin.cases with
    | zero =>
      have h0 : j = 0 := e.injective (hej.trans (show e 0 = 0 by rfl).symm)
      rw [MvPolynomial.finSuccEquiv_X_zero, h0]
      exact Polynomial.eval₂_X _ _
    | succ i =>
      have hi : j = e.symm i.succ := e.eq_symm_apply.mpr hej
      rw [MvPolynomial.finSuccEquiv_X_succ, hi]
      change (Polynomial.C (MvPolynomial.X i)).eval₂ f.toRingHom x = _
      rw [Polynomial.eval₂_C]
      exact MvPolynomial.aeval_X _ _
  have hcomp : Function.Injective (g.toRingHom.comp f.toRingHom) := by
    change Function.Injective (g.comp f)
    rw [hf]
    exact hsmall
  have hh' : Function.Injective (Polynomial.eval₂RingHom f.toRingHom x) := by
    apply polynomial_eval_injective_of_regular_specialization (g := g.toRingHom)
    · exact hcomp
    · exact hxreg
    · exact hx
  have hh : Function.Injective H := by
    intro p r h
    exact hh' h
  change Function.Injective F
  rw [← hH]
  exact hh.comp E.injective

/-- Regularity of the top characteristic coefficient in each positive
rank up to the given rank implies independence of all the coefficients
in the universal standard reflection algebra. -/
theorem standardMinorParameters_injective_of_top_regular {q : K} (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    (hregular : ∀ m, 0 < m → m ≤ n →
      Function.Injective (universalStandardMinor q m (m + 1) * ·)) :
    Function.Injective (standardMinorParameters hq n hdiag hw) := by
  induction n with
  | zero => exact standardMinorParameters_rankOne_injective hq hdiag hw
  | succ n ih =>
    have hw₀ (k : ℕ) (hk : 0 < k) (hle : k ≤ n + 1) : newtonWeight q k ≠ 0 :=
      hw k hk (by omega)
    have hsmall := ih hw₀ (fun m hm hmn => hregular m hm (by omega))
    have hw' (k : ℕ) (hk : 0 < k) (hle : k ≤ 1 + (n + 1)) : newtonWeight q k ≠ 0 :=
      hw k hk (by omega)
    have out := standardMinorParameters_injective_step hq n hdiag hw' hw₀ hsmall
      (hregular (1 + n) (by omega) (by omega))
    have transport (m : ℕ) (hm : m = 1 + n)
        (hwₘ : ∀ k, 0 < k → k ≤ m + 1 → newtonWeight q k ≠ 0) :
        Function.Injective (standardMinorParameters hq m hdiag hwₘ) := by
      subst m
      exact out
    exact transport (n + 1) (Nat.add_comm n 1) hw

/-- The normalized determinant differs from the largest minor by a
nonzero scalar, so regularity of either implies regularity of the other. -/
theorem universalStandardMinor_top_regular_iff {q : K} (hq : q ≠ 0) (n : ℕ) :
    Function.Injective (universalStandardMinor q n (n + 1) * ·) ↔
      Function.Injective (GeneralLinear.determinant q n * ·) := by
  let B := GeneralLinear.Base q n
  let c : K := q ^ (1 - ((n + 1 : ℕ) : ℤ))
  let a : B := universalStandardMinor q n (n + 1)
  let b : B := algebraMap K B c
  have hc : c ≠ 0 := zpow_ne_zero _ hq
  have hb : algebraMap K B c⁻¹ * b = 1 := by
    rw [show b = algebraMap K B c by rfl, ← map_mul, inv_mul_cancel₀ hc, map_one]
  change Function.Injective (a * ·) ↔ Function.Injective ((b * a) * ·)
  constructor
  · intro ha x y h
    apply ha
    have hh := congrArg (algebraMap K B c⁻¹ * ·) h
    change algebraMap K B c⁻¹ * ((b * a) * x) = algebraMap K B c⁻¹ * ((b * a) * y) at hh
    simpa only [← mul_assoc, hb, one_mul] using hh
  · intro ha x y h
    apply ha
    simpa only [mul_assoc] using congrArg (b * ·) h

/-- Regularity of the normalized determinants in the standard universal
algebras implies algebraic independence of the characteristic minors. -/
theorem standardMinorParameters_injective_of_determinant_regular {q : K} (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    (hregular : ∀ m, 0 < m → m ≤ n →
      Function.Injective (GeneralLinear.determinant q m * ·)) :
    Function.Injective (standardMinorParameters hq n hdiag hw) :=
  standardMinorParameters_injective_of_top_regular hq n hdiag hw
    (fun m hm hmn => (universalStandardMinor_top_regular_iff hq m).mpr (hregular m hm hmn))

/-- Evaluation at the scalar identity matrix is already sufficient to
show nonvanishing of the largest universal standard characteristic minor. -/
theorem universalStandardMinor_top_ne_zero {q : K} (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0) :
    universalStandardMinor q n (n + 1) ≠ 0 := by
  let L := Matrix.scalar (Fin (n + 1)) (1 : K)
  let f := Reflection.lift (standardR q) L (standardScalar_satisfies q 1 n)
  have hf : (Reflection.generators (standardR q)).map f = L :=
    Matrix.ext (Reflection.lift_generators (standardR q) L (standardScalar_satisfies q 1 n))
  intro h
  have hz : GeneralLinear.determinant q n = 0 := by
    change _ * universalStandardMinor q n (n + 1) = 0
    rw [h, mul_zero]
  have hh := congrArg f hz
  change f (standardDeterminant1995 q n (Reflection.generators (standardR q))) = f 0 at hh
  rw [standardDeterminant1995_map_hom, hf, map_zero, standardDeterminant1995_scalar hq n 1 hdiag hw] at hh
  exact (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hq))
    (pow_ne_zero _ (mul_ne_zero one_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hq)))))) hh

/-- A domain result for the standard reflection algebras gives
independence of the complete family of characteristic minors. -/
theorem standardMinorParameters_injective_of_noZeroDivisors {q : K} (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    (hdom : ∀ m, 0 < m → m ≤ n → NoZeroDivisors (GeneralLinear.Base q m)) :
    Function.Injective (standardMinorParameters hq n hdiag hw) := by
  apply standardMinorParameters_injective_of_top_regular
  intro m hm hmn x y h
  let := hdom m hm hmn
  have hn := universalStandardMinor_top_ne_zero hq m hdiag (fun k hk hkm => hw k hk (by omega))
  exact mul_left_cancel₀ hn h

end

end QuantumCharacteristicIdentities
