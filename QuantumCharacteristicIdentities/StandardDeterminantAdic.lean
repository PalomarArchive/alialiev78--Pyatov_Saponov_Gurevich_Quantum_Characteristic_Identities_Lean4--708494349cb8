module

public import QuantumCharacteristicIdentities.StandardDeterminantLaurent
public import QuantumCharacteristicIdentities.StandardLaurentFiber
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-! # Regularity from the classical fiber -/

@[expose] public section

namespace QuantumCharacteristicIdentities

/-- Left regularity lifts through a central, regular, separated parameter
when its principal ideal is the kernel of the specialization. -/
theorem leftMul_injective_of_separated_specialization {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (a t : A) (ht : Commute a t)
    (htreg : Function.Injective fun x : A => t * x)
    (hker : ∀ x : A, f x = 0 → ∃ y, x = t * y)
    (hsep : ∀ x : A, (∀ k : ℕ, ∃ y, x = t ^ k * y) → x = 0)
    (hreg : Function.Injective fun x : B => f a * x) :
    Function.Injective fun x : A => a * x := by
  have ha (x : A) (hx : a * x = 0) (k : ℕ) : ∃ y, x = t ^ k * y := by
    induction k generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      have hx' : f a * f x = f a * 0 := by simp [← map_mul, hx]
      obtain ⟨y, rfl⟩ := hker x (hreg hx')
      have hy : a * y = 0 := by
        apply htreg
        calc
          t * (a * y) = a * (t * y) := by rw [← mul_assoc, ← ht.eq, mul_assoc]
          _ = t * 0 := by simpa using hx
      obtain ⟨z, rfl⟩ := ih y hy
      exact ⟨z, by rw [pow_succ', mul_assoc]⟩
  intro x y h
  change a * x = a * y at h
  apply sub_eq_zero.mp
  exact hsep (x - y) (ha (x - y) (by rw [mul_sub, h, sub_self]))

private theorem eq_zero_of_dvd_pow_algebraMap {C A : Type*} [CommRing C] [IsDomain C]
    [IsNoetherianRing C] [Ring A] [Algebra C A] [Module.Free C A] (t : C) (ht : ¬ IsUnit t)
    (x : A) (h : ∀ k : ℕ, ∃ y, x = (algebraMap C A t) ^ k * y) : x = 0 := by
  classical
  let b := Module.Free.chooseBasis C A
  have hspan : Ideal.span {t} ≠ ⊤ := by simpa [Ideal.span_singleton_eq_top] using ht
  have hz : (⨅ k : ℕ, Ideal.span {t} ^ k : Ideal C) = ⊥ :=
    (Ideal.span {t}).iInf_pow_eq_bot_of_isDomain hspan
  apply b.repr.injective
  rw [map_zero]
  ext i
  change b.repr x i = 0
  have hi : b.repr x i ∈ (⨅ k : ℕ, Ideal.span {t} ^ k : Ideal C) := by
    apply Ideal.mem_iInf.mpr
    intro k
    obtain ⟨y, rfl⟩ := h k
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨b.repr y i, ?_⟩
    rw [← map_pow, ← Algebra.smul_def, map_smul]
    rfl
  simpa [hz] using hi

/-- A free coefficient module gives both parameter regularity and the
separatedness needed by `leftMul_injective_of_separated_specialization`. -/
theorem leftMul_injective_of_free_specialization {C A B : Type*} [CommRing C] [IsDomain C]
    [IsNoetherianRing C] [Ring A] [Algebra C A] [Module.Free C A] [Ring B]
    (f : A →+* B) (a : A) (t : C) (ht : t ≠ 0) (htu : ¬ IsUnit t)
    (hker : ∀ x : A, f x = 0 → ∃ y, x = algebraMap C A t * y)
    (hreg : Function.Injective fun x : B => f a * x) :
    Function.Injective fun x : A => a * x := by
  apply leftMul_injective_of_separated_specialization f a (algebraMap C A t)
    (Algebra.commute_algebraMap_left .. |>.symm) _ hker
    (eq_zero_of_dvd_pow_algebraMap t htu) hreg
  simpa only [← Algebra.smul_def] using (smul_right_injective A ht :
    Function.Injective fun x : A => t • x)

open scoped LaurentPolynomial Polynomial

variable {K : Type*} [Field K]

private theorem coordinateDeterminant_ne_zero (n : ℕ) :
    (Matrix.of (fun i j : Fin (n + 1) => MvPolynomial.X (i, j) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K))).det ≠ 0 := by
  intro h
  let I := Fin (n + 1)
  let G : Matrix I I (MvPolynomial (I × I) K) := Matrix.of fun i j => MvPolynomial.X (i, j)
  let e : MvPolynomial (I × I) K →ₐ[K] K := MvPolynomial.aeval fun x => (1 : Matrix I I K) x.1 x.2
  have he : e.mapMatrix G = 1 := Matrix.ext fun i j => MvPolynomial.aeval_X (fun x : I × I =>
    (1 : Matrix I I K) x.1 x.2) (i, j)
  change G.det = 0 at h
  have hz := congrArg e h
  rw [map_zero, AlgHom.map_det, he, Matrix.det_one] at hz
  exact one_ne_zero hz

theorem standardLaurentDeterminant_classical_regular [CharZero K] (n : ℕ) :
    Function.Injective fun x : GeneralLinear.Base (1 : K) n =>
      standardLaurentSpecialize (1 : Kˣ) (standardLaurentDeterminant K n) * x := by
  let e := classicalReflectionEquiv (K := K) (I := Fin (n + 1))
  have ht : tensorEpsilonSquaredNorm (1 : K) (n + 1) ≠ 0 := by
    refine tensorEpsilonSquaredNorm_ne_zero (1 : K) one_ne_zero (n + 1) fun i _ => ?_
    simpa [qInteger] using (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i) : ((i + 1 : ℕ) : K) ≠ 0)
  have hd : e (standardLaurentSpecialize (1 : Kˣ) (standardLaurentDeterminant K n)) ≠ 0 := by
    rw [standardLaurentDeterminant_specialize_one]
    exact smul_ne_zero ht (coordinateDeterminant_ne_zero (K := K) n)
  intro x y h
  apply e.injective
  apply mul_left_cancel₀ hd
  simpa only [map_mul] using congrArg e h

/-- A free Laurent module structure on the standard reflection algebra
implies regularity of the Laurent determinant by its classical fiber. -/
theorem standardLaurentDeterminant_regular_of_free [CharZero K] (n : ℕ)
    [Module.Free K[T;T⁻¹] (LaurentReflection K n)] :
    Function.Injective fun x : LaurentReflection K n => standardLaurentDeterminant K n * x := by
  let C := K[T;T⁻¹]
  let A := LaurentReflection K n
  have : IsDomain C := IsLocalization.Away.isDomain (S := C) (Polynomial.X_ne_zero (R := K))
  have : IsNoetherianRing C := IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : K[X])) C inferInstance
  let t : C := laurentParameterDifference (1 : Kˣ)
  have ht : t ≠ 0 := by
    have h : t = (Polynomial.X - Polynomial.C (1 : K)).toLaurent := by
      simp [t, laurentParameterDifference]
    rw [h, Polynomial.toLaurent_ne_zero]
    exact Polynomial.X_sub_C_ne_zero 1
  have htu : ¬ IsUnit t := by
    intro h
    have he := h.map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ))
    rw [laurentParameterDifference_eval] at he
    exact not_isUnit_zero he
  let f := standardLaurentSpecialize (I := Fin (n + 1)) (1 : Kˣ)
  have hker (x : A) (hx : f x = 0) : ∃ y, x = algebraMap C A t * y := by
    change x ∈ RingHom.ker (standardLaurentSpecialize (I := Fin (n + 1)) (1 : Kˣ)) at hx
    rw [standardLaurentSpecialize_ker] at hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hx
    exact ⟨y, hy.symm.trans (Algebra.commutes t y).symm⟩
  exact leftMul_injective_of_free_specialization f (standardLaurentDeterminant K n) t ht htu
    hker (standardLaurentDeterminant_classical_regular n)

/-- Injective fraction representations preserve left regularity when every
target element has a denominator commuting with the given element. -/
theorem leftMul_injective_of_fractions {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Injective f) (a : A)
    (hden : ∀ x : B, ∃ z y : A, Commute a z ∧ IsUnit (f z) ∧ f z * x = f y)
    (hreg : Function.Injective fun x : A => a * x) :
    Function.Injective fun x : B => f a * x := by
  have hz (x : B) (hx : f a * x = 0) : x = 0 := by
    obtain ⟨z, y, hcomm, hz, hy⟩ := hden x
    have h : f (a * y) = f 0 := by
      rw [map_mul, ← hy, ← mul_assoc, (hcomm.map f).eq, mul_assoc, hx, mul_zero, map_zero]
    have hy0 := hreg (show a * y = a * 0 by rw [mul_zero]; exact hf h)
    rw [hy0, map_zero] at hy
    exact hz.mul_left_cancel (hy.trans (mul_zero _).symm)
  intro x y h
  change f a * x = f a * y at h
  exact sub_eq_zero.mp (hz (x - y) (by rw [mul_sub, h, sub_self]))

variable {F : Type*} [Field F]

/-- The quantum determinant is regular after a fraction-field base change
of the Laurent reflection algebra, provided its Laurent module is free. -/
theorem standardDeterminant_regular_of_laurent_fractions [CharZero K] (n : ℕ)
    [Module.Free K[T;T⁻¹] (LaurentReflection K n)] (c : K →+* F) (q : Fˣ)
    (f : LaurentReflection K n →+* GeneralLinear.Base (q : F) n) (hf : Function.Injective f)
    (hgen : ∀ i j : Fin (n + 1),
      f (Reflection.generators standardLaurentBraid i j) = Reflection.generators (standardR (q : F)) i j)
    (hscalar : ∀ r : K[T;T⁻¹], f (algebraMap K[T;T⁻¹] _ r) =
      algebraMap F _ (LaurentPolynomial.eval₂ c q r))
    (hden : ∀ x : GeneralLinear.Base (q : F) n, ∃ r : K[T;T⁻¹], ∃ y : LaurentReflection K n,
      LaurentPolynomial.eval₂ c q r ≠ 0 ∧ f (algebraMap K[T;T⁻¹] _ r) * x = f y)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (q : F) k ≠ 0) :
    Function.Injective fun x : GeneralLinear.Base (q : F) n => GeneralLinear.determinant (q : F) n * x := by
  have hreg := leftMul_injective_of_fractions f hf (standardLaurentDeterminant K n) (by
    intro x
    obtain ⟨r, y, hr, hy⟩ := hden x
    refine ⟨algebraMap K[T;T⁻¹] _ r, y, ?_, ?_, hy⟩
    · exact (Algebra.commute_algebraMap_left r _).symm
    · rw [hscalar]
      exact (isUnit_iff_ne_zero.mpr hr).map (algebraMap F _))
    (standardLaurentDeterminant_regular_of_free n)
  intro x y h
  apply hreg
  change f (standardLaurentDeterminant K n) * x = f (standardLaurentDeterminant K n) * y
  rw [standardLaurentDeterminant_map_of_eval c q n f hgen hscalar hw, smul_mul_assoc,
    smul_mul_assoc, show GeneralLinear.determinant (q : F) n * x = _ from h]

end QuantumCharacteristicIdentities
