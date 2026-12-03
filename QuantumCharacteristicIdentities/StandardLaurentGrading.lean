module

public import QuantumCharacteristicIdentities.StandardPBWLaurent
public import QuantumCharacteristicIdentities.StandardCenterNakayama
public import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-! # Bounded-degree pieces of the Laurent reflection algebra

Scaling all reflection generators by a central polynomial indeterminate
defines a grading by word length. Its cutoff projections preserve the
bounded-degree spans, which are finitely generated.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial Polynomial
open StandardPBW

section Scaling

variable {C I A : Type*} [CommRing C] [Fintype I] [DecidableEq I] [Ring A] [Algebra C A]

theorem reflection_center_smul (R : Matrix (I × I) (I × I) C)
    (L : Matrix I I A) (a : Subalgebra.center C A) (h : Reflection.Satisfies R L) :
    Reflection.Satisfies R (a • L) := by
  have hleg : Reflection.firstLeg (a • L) = a • Reflection.firstLeg L := by
    apply Matrix.ext
    intro i j
    by_cases hij : i.2 = j.2 <;> simp [Reflection.firstLeg, hij, Matrix.smul_apply]
  have hm (M N : Matrix (I × I) (I × I) A) : M * (a • N) = a • (M * N) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change M i k * ((a : A) * N k j) = (a : A) * (M i k * N k j)
    rw [← mul_assoc, Subalgebra.mem_center_iff.mp a.2 (M i k), mul_assoc]
  unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight at h ⊢
  simp only [hleg, hm, Matrix.smul_mul, h]

/-- The indeterminate viewed as a central scalar of the polynomial ring. -/
noncomputable def polynomialCentralVariable (C A : Type*) [CommRing C] [Ring A] [Algebra C A] :
    Subalgebra.center C (Polynomial A) :=
  ⟨Polynomial.X, Subalgebra.mem_center_iff.mpr fun p => (Polynomial.commute_X p).eq.symm⟩

theorem reflection_satisfies_polynomial_scaling (R : Matrix (I × I) (I × I) C)
    (L : Matrix I I A) (hL : Reflection.Satisfies R L) :
    Reflection.Satisfies R
      (polynomialCentralVariable C A •
        L.map (Polynomial.CAlgHom : A →ₐ[C] Polynomial A)) :=
  reflection_center_smul _ _ _ (hL.map (Polynomial.CAlgHom : A →ₐ[C] Polynomial A))

variable (R : Matrix (I × I) (I × I) C)

set_option maxHeartbeats 800000 in
/-- The scaling coaction sending an entry of the reflection matrix to that
entry times the central polynomial indeterminate. -/
noncomputable def reflectionPolynomialScaling :
    Reflection.Algebra R →ₐ[C] Polynomial (Reflection.Algebra R) :=
  Reflection.lift R _
    (reflection_satisfies_polynomial_scaling R _ (Reflection.generators_satisfy R))

@[simp] theorem reflectionPolynomialScaling_generator (i j : I) :
    reflectionPolynomialScaling R (Reflection.generators R i j) =
      Polynomial.X * Polynomial.C (Reflection.generators R i j) := by
  unfold reflectionPolynomialScaling
  rw [Reflection.lift_generators]
  rfl

theorem reflectionPolynomialScaling_word (w : List (I × I)) :
    reflectionPolynomialScaling R (wordProduct (Reflection.generators R) w) =
      Polynomial.X ^ w.length * Polynomial.C (wordProduct (Reflection.generators R) w) := by
  induction w with
  | nil => simp [wordProduct]
  | cons a w ih =>
    rw [show wordProduct (Reflection.generators R) (a :: w) =
        Reflection.generators R a.1 a.2 * wordProduct (Reflection.generators R) w from rfl,
      map_mul, reflectionPolynomialScaling_generator, ih, List.length_cons, pow_succ',
      map_mul]
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← Polynomial.X_pow_mul_C, mul_assoc]

/-- Extract word-length degree `d` using polynomial scaling. -/
noncomputable def reflectionDegreeProjection (d : ℕ) :
    Reflection.Algebra R →ₗ[C] Reflection.Algebra R where
  toFun x := (reflectionPolynomialScaling R x).coeff d
  map_add' x y := by rw [map_add, Polynomial.coeff_add]
  map_smul' a x := by
    rw [map_smul, Polynomial.coeff_smul, RingHom.id_apply]

theorem reflectionDegreeProjection_word (d : ℕ) (w : List (I × I)) :
    reflectionDegreeProjection R d (wordProduct (Reflection.generators R) w) =
      if d = w.length then wordProduct (Reflection.generators R) w else 0 := by
  change (reflectionPolynomialScaling R (wordProduct (Reflection.generators R) w)).coeff d = _
  rw [reflectionPolynomialScaling_word, Polynomial.X_pow_mul_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]

/-- Project onto lengths at most `d`. -/
noncomputable def reflectionDegreeCutoff (d : ℕ) :
    Reflection.Algebra R →ₗ[C] Reflection.Algebra R :=
  ∑ i ∈ Finset.range (d + 1), reflectionDegreeProjection R i

theorem reflectionDegreeCutoff_word (d : ℕ) (w : List (I × I)) :
    reflectionDegreeCutoff R d (wordProduct (Reflection.generators R) w) =
      if w.length ≤ d then wordProduct (Reflection.generators R) w else 0 := by
  simp only [reflectionDegreeCutoff, LinearMap.sum_apply, reflectionDegreeProjection_word,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

/-- Span of all words of length at most `d`. -/
def reflectionBoundedWords (d : ℕ) : Submodule C (Reflection.Algebra R) :=
  Submodule.span C {x | ∃ w : List (I × I), w.length ≤ d ∧
    x = wordProduct (Reflection.generators R) w}

theorem reflectionBoundedWords_fg (d : ℕ) : (reflectionBoundedWords R d).FG := by
  apply Submodule.fg_span
  let v (w : Σ i : Fin (d + 1), Fin i.val → I × I) :=
    wordProduct (Reflection.generators R) (List.ofFn w.2)
  apply (Set.finite_range v).subset
  rintro _ ⟨w, hlen, rfl⟩
  let i : Fin (d + 1) := ⟨w.length, Nat.lt_succ_of_le hlen⟩
  exact ⟨⟨i, w.get⟩, by simp [v, List.ofFn_get]⟩

theorem reflectionDegreeCutoff_eq_of_mem (d : ℕ) {x : Reflection.Algebra R}
    (hx : x ∈ reflectionBoundedWords R d) : reflectionDegreeCutoff R d x = x := by
  refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hx
  · rintro _ ⟨w, hw, rfl⟩
    rw [reflectionDegreeCutoff_word, ite_eq_left hw]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro a x _ hx
    rw [map_smul, hx]

end Scaling

section Laurent

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

local notation "C" => K[T;T⁻¹]
local notation "R" => (standardLaurentBraid (K := K) (I := I))
local notation "𝒜" => Reflection.Algebra R

private theorem laurentReflection_allWords_span :
    (Submodule.span C (Set.range (wordProduct (Reflection.generators R)))) = ⊤ := by
  apply top_unique
  rw [← laurentOrderedWordSpan_eq_top (K := K) (I := I)]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, _, rfl⟩
  exact ⟨w, rfl⟩

/-- The cutoff maps the entire Laurent reflection algebra into the bounded word span. -/
theorem laurentReflectionDegreeCutoff_mem (d : ℕ) (x : 𝒜) :
    reflectionDegreeCutoff R d x ∈ reflectionBoundedWords R d := by
  have hx : x ∈ Submodule.span C (Set.range (wordProduct (Reflection.generators R))) := by
    rw [laurentReflection_allWords_span]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl⟩
    rw [reflectionDegreeCutoff_word]
    split_ifs with h
    · exact Submodule.subset_span ⟨w, h, rfl⟩
    · exact (reflectionBoundedWords R d).zero_mem
  · rw [map_zero]
    exact (reflectionBoundedWords R d).zero_mem
  · intro a b _ _ ha hb
    rw [map_add]
    exact (reflectionBoundedWords R d).add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact (reflectionBoundedWords R d).smul_mem a hb

/-- Cancellation of a scalar implies saturation of every bounded-degree piece. -/
theorem laurentReflectionBoundedWords_saturated (π : C)
    (hπ : Function.Injective (fun x : 𝒜 => π • x)) (d : ℕ) (x : 𝒜)
    (hx : π • x ∈ reflectionBoundedWords R d) :
    x ∈ reflectionBoundedWords R d := by
  have hcut := reflectionDegreeCutoff_eq_of_mem R d hx
  rw [map_smul] at hcut
  rw [← hπ hcut]
  exact laurentReflectionDegreeCutoff_mem d x

/-- Taking larger word bounds enlarges the finite-degree span. -/
theorem reflectionBoundedWords_mono :
    Monotone (reflectionBoundedWords R) := by
  intro d e h
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans h, rfl⟩

/-- Every Laurent reflection element lies in a bounded-degree piece. -/
theorem laurentReflection_exists_boundedWords (x : 𝒜) :
    ∃ d, x ∈ reflectionBoundedWords R d := by
  have hx : x ∈ Submodule.span C (Set.range (wordProduct (Reflection.generators R))) := by
    rw [laurentReflection_allWords_span]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨w, rfl⟩
    exact ⟨w.length, Submodule.subset_span ⟨w, le_rfl, rfl⟩⟩
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro a b _ _ ⟨m, ha⟩ ⟨n, hb⟩
    exact ⟨max m n, Submodule.add_mem _
      (reflectionBoundedWords_mono (le_max_left m n) ha)
      (reflectionBoundedWords_mono (le_max_right m n) hb)⟩
  · rintro a b _ ⟨d, hb⟩
    exact ⟨d, Submodule.smul_mem _ a hb⟩

/-- The central part of each bounded-degree span is finitely generated. -/
theorem laurentReflection_center_boundedWords_fg (d : ℕ) :
    (centerInSubmodule (reflectionBoundedWords R d)).FG := by
  let : IsNoetherianRing C :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial K)) C inferInstance
  exact (reflectionBoundedWords_fg R d).of_le inf_le_left

end Laurent

end QuantumCharacteristicIdentities
