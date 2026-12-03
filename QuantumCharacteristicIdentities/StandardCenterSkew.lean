module

public import Mathlib.Algebra.SkewMonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain

/-!
# The centralizer in the dilated Laurent model

The Laurent exponent records the imbalance between the two off-diagonal
entries. Commuting with the diagonal variable kills every nonzero Laurent
exponent. Commuting with the positive shift then kills each positive
polynomial degree in the diagonal variable.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RankTwo

noncomputable section

open Polynomial SkewMonoidAlgebra
open scoped Polynomial

section AbstractSkew

variable {B G : Type*} [CommRing B] [IsDomain B] [CommGroup G] [MulSemiringAction G B]

/-- If all nontrivial shifts move `a`, commuting with `a` forces Laurent
support at the identity. Commuting also with a shift fixes that coefficient. -/
theorem skewCentralizer_single {a : B} (ha : ∀ g : G, g ≠ 1 → g • a ≠ a)
    (s : G) (f : SkewMonoidAlgebra B G)
    (h₁ : Commute f (single (1 : G) a)) (h₂ : Commute f (single s 1)) :
    f = single 1 (f.coeff 1) ∧ s • f.coeff 1 = f.coeff 1 := by
  classical
  constructor
  · apply SkewMonoidAlgebra.ext
    intro g
    by_cases hg : g = 1
    · subst g
      simp
    · have he := congrArg (fun z : SkewMonoidAlgebra B G => z.coeff g) h₁.eq
      rw [coeff_mul_single_one, coeff_single_one_mul, mul_comm a] at he
      have hz : f.coeff g = 0 := by
        have hh : f.coeff g * (g • a - a) = 0 := by rw [mul_sub, he, sub_self]
        exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (ha g hg))
      rw [hz, coeff_single_apply, ite_eq_right (Ne.symm hg)]
  · have he := congrArg (fun z : SkewMonoidAlgebra B G => z.coeff s) h₂.eq
    simpa only [coeff_mul_single, coeff_single_mul, mul_inv_cancel, inv_mul_cancel,
      one_smul, mul_one, one_mul, smul_one] using he.symm

end AbstractSkew

section Scaling

variable {B : Type*} [CommRing B]

/-- The ring endomorphism obtained by substituting `r X` for `X`. -/
def dilate (r : B) : B[X] →+* B[X] := eval₂RingHom C (C r * X)

@[simp] theorem dilate_C (r b : B) : dilate r (C b) = C b := by simp [dilate]
@[simp] theorem dilate_X (r : B) : dilate r X = C r * X := by simp [dilate]

private theorem dilate_monomial (r : B) (n : ℕ) (b : B) :
    dilate r (monomial n b) = monomial n (r ^ n * b) := by
  change eval₂ C (C r * X) (monomial n b) = _
  rw [eval₂_monomial, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, mul_comm b,
    C_mul_X_pow_eq_monomial]

/-- Dilating the variable scales its coefficient of degree `n` by `r^n`. -/
@[simp] theorem coeff_dilate (r : B) (p : B[X]) (n : ℕ) :
    (dilate r p).coeff n = r ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial i b => by_cases hi : i = n <;> simp [dilate_monomial, coeff_monomial, hi]

@[simp] theorem dilate_one (p : B[X]) : dilate 1 p = p := by ext; simp

theorem dilate_dilate (r s : B) (p : B[X]) : dilate r (dilate s p) = dilate (r * s) p := by
  ext n
  simp [mul_pow, mul_assoc]

/-- Coefficient ring of the skew Laurent model, equipped with the action
that dilates the polynomial variable by powers of the fixed scalar unit. -/
def DilatedCoefficients (_r : Bˣ) := B[X]

instance (r : Bˣ) : CommRing (DilatedCoefficients r) := inferInstanceAs (CommRing B[X])
instance (r : Bˣ) [IsDomain B] : IsDomain (DilatedCoefficients r) := inferInstanceAs (IsDomain B[X])

instance (r : Bˣ) : MulSemiringAction (Multiplicative ℤ) (DilatedCoefficients r) where
  smul g p := dilate ((r ^ g.toAdd : Bˣ) : B) p
  one_smul p := by
    change dilate ((r ^ (0 : ℤ) : Bˣ) : B) (show B[X] from p) = _
    rw [zpow_zero, Units.val_one, dilate_one]
  mul_smul g h p := by
    unfold DilatedCoefficients at p
    change dilate ((r ^ (g.toAdd + h.toAdd) : Bˣ) : B) p =
      dilate ((r ^ g.toAdd : Bˣ) : B) (dilate ((r ^ h.toAdd : Bˣ) : B) p)
    rw [zpow_add, Units.val_mul, dilate_dilate]
  smul_zero g := map_zero (dilate ((r ^ g.toAdd : Bˣ) : B))
  smul_add g := map_add (dilate ((r ^ g.toAdd : Bˣ) : B))
  smul_one g := map_one (dilate ((r ^ g.toAdd : Bˣ) : B))
  smul_mul g := map_mul (dilate ((r ^ g.toAdd : Bˣ) : B))

theorem dilated_smul_def (r : Bˣ) (g : Multiplicative ℤ) (p : DilatedCoefficients r) :
    g • p = (dilate ((r ^ g.toAdd : Bˣ) : B) p : B[X]) := rfl

theorem dilated_smul_C (r : Bˣ) (g : Multiplicative ℤ) (b : B) :
    g • (show DilatedCoefficients r from C b) = (C b : B[X]) :=
  dilate_C _ _

theorem dilated_smul_X (r : Bˣ) (g : Multiplicative ℤ) :
    g • (show DilatedCoefficients r from (X : B[X])) = (C ((r ^ g.toAdd : Bˣ) : B) * X : B[X]) :=
  dilate_X _

instance {K : Type*} [CommRing K] [Algebra K B] (r : Bˣ) : Algebra K (DilatedCoefficients r) :=
  inferInstanceAs (Algebra K B[X])

instance {K : Type*} [CommRing K] [Algebra K B] (r : Bˣ) :
    SMulCommClass (Multiplicative ℤ) K (DilatedCoefficients r) where
  smul_comm g k p := by
    unfold DilatedCoefficients at p
    change dilate ((r ^ g.toAdd : Bˣ) : B) (k • p) = k • dilate ((r ^ g.toAdd : Bˣ) : B) p
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply, dilate_C]

/-- The skew Laurent ring in the rank-two center calculation. -/
abbrev DilatedLaurent (r : Bˣ) := SkewMonoidAlgebra (DilatedCoefficients r) (Multiplicative ℤ)

/-- A Laurent monomial with polynomial coefficient. -/
def dilatedTerm (r : Bˣ) (z : ℤ) (p : B[X]) : DilatedLaurent r :=
  single (Multiplicative.ofAdd z) (show DilatedCoefficients r from p)

theorem dilatedTerm_mul (r : Bˣ) (z w : ℤ) (p p' : B[X]) :
    dilatedTerm r z p * dilatedTerm r w p' =
      dilatedTerm r (z + w) (p * dilate ((r ^ z : Bˣ) : B) p') := by
  unfold dilatedTerm
  rw [single_mul_single]
  rfl

theorem dilatedTerm_zero_sub (r : Bˣ) (p p' : B[X]) :
    dilatedTerm r 0 (p - p') = dilatedTerm r 0 p - dilatedTerm r 0 p' :=
  map_sub (singleAddHom (1 : Multiplicative ℤ)) p p'

theorem dilatedTerm_zero_add (r : Bˣ) (p p' : B[X]) :
    dilatedTerm r 0 (p + p') = dilatedTerm r 0 p + dilatedTerm r 0 p' :=
  map_add (singleAddHom (1 : Multiplicative ℤ)) p p'

theorem dilatedTerm_smul {K : Type*} [CommRing K] [Algebra K B]
    (r : Bˣ) (k : K) (z : ℤ) (p : B[X]) :
    k • dilatedTerm r z p = dilatedTerm r z (k • p) := smul_single _ _ _

/-- Centralizing both the polynomial variable and the Laurent shift leaves
precisely a constant Laurent monomial with constant polynomial coefficient. -/
theorem dilatedLaurent_centralizer [IsDomain B] (r : Bˣ)
    (hr : ∀ z : ℤ, z ≠ 0 → r ^ z ≠ 1) (f : DilatedLaurent r)
    (h₁ : Commute f (single (1 : Multiplicative ℤ) (X : DilatedCoefficients r)))
    (h₂ : Commute f (single (Multiplicative.ofAdd (1 : ℤ)) 1)) :
    ∃ b : B, f = single 1 (C b) := by
  let a : DilatedCoefficients r := X
  have ha (g : Multiplicative ℤ) (hg : g ≠ 1) : g • a ≠ a := by
    intro he
    change dilate ((r ^ g.toAdd : Bˣ) : B) X = X at he
    have hf := congrArg (fun p : B[X] => p.coeff 1) he
    have hh : r ^ g.toAdd = 1 := by apply Units.ext; simpa using hf
    exact hr g.toAdd hg hh
  obtain ⟨h, hf⟩ := skewCentralizer_single ha _ f h₁ h₂
  let p : B[X] := f.coeff 1
  refine ⟨p.coeff 0, h.trans ?_⟩
  have hfixed : dilate (r : B) p = p := by
    change dilate ((r ^ (1 : ℤ) : Bˣ) : B) p = p at hf
    rwa [zpow_one] at hf
  apply congrArg (fun t : B[X] => single (1 : Multiplicative ℤ) (show DilatedCoefficients r from t))
  change p = C (p.coeff 0)
  apply Polynomial.ext
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · have he : (r : B) ^ n * p.coeff n = p.coeff n :=
      (coeff_dilate (r : B) p n).symm.trans (congrArg (fun y : B[X] => y.coeff n) hfixed)
    have hpow : (r : B) ^ n ≠ 1 := by
      intro hpow
      exact hr (n : ℤ) (by exact_mod_cast hn) (Units.ext (by simpa using hpow))
    have hz : ((r : B) ^ n - 1) * p.coeff n = 0 := by
      rw [sub_mul, one_mul, he, sub_self]
    rw [coeff_C, ite_eq_right hn, (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hpow)]

end Scaling

end

end QuantumCharacteristicIdentities.RankTwo
