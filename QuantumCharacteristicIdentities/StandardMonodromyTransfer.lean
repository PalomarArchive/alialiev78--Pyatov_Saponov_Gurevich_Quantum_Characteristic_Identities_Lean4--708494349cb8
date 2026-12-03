module

public import QuantumCharacteristicIdentities.StandardPBWCriterion
public import QuantumCharacteristicIdentities.StandardMonodromyPadding
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Localization.Submodule

/-! # Specialization and affine transport for monodromy tests -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped LaurentPolynomial BigOperators Polynomial

noncomputable section

variable {K M N W : Type*} [Field K] [AddCommGroup M] [Module K[T;T⁻¹] M]
  [AddCommGroup N] [Module K N]

private theorem classicalDifference_ne_zero :
    laurentParameterDifference (1 : Kˣ) ≠ 0 := by
  intro h
  have e : LaurentPolynomial.T 1 = LaurentPolynomial.C (1 : K) := sub_eq_zero.mp h
  have hd := congrArg LaurentPolynomial.degree e
  rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_C one_ne_zero] at hd
  norm_num at hd

private theorem classicalDifference_not_isUnit :
    ¬IsUnit (laurentParameterDifference (1 : Kˣ)) := by
  intro h
  have hx := h.map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ))
  rw [laurentParameterDifference_eval] at hx
  exact not_isUnit_zero hx

/-- Independence in a specialization at one lifts to the Laurent ring
when the source of the specialization is regular at the parameter difference. -/
theorem linearIndependent_of_classical_laurent_specialization
    (v : W → M) (sp : M →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)] N)
    (hreg : ∀ x : M, laurentParameterDifference (1 : Kˣ) • x = 0 → x = 0)
    (hsp : LinearIndependent K (sp ∘ v)) :
    LinearIndependent K[T;T⁻¹] v := by
  classical
  have : IsNoetherianRing K[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : K[X]))
      K[T;T⁻¹] inferInstance
  rw [linearIndependent_iff']
  intro S g he i hi
  by_contra hgi
  let d := laurentParameterDifference (1 : Kˣ)
  obtain ⟨n, z, hdz, hz⟩ := WfDvdMonoid.max_power_factor' hgi
    (classicalDifference_not_isUnit (K := K))
  have heval (a : W → K[T;T⁻¹]) (ha : ∑ j ∈ S, a j • v j = 0) :
      ∀ j ∈ S, LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) (a j) = 0 := by
    apply (linearIndependent_iff'.mp hsp) S
    simpa only [map_sum, map_smulₛₗ, map_zero, Function.comp_apply] using congrArg sp ha
  have reduce (a : W → K[T;T⁻¹]) (ha : ∑ j ∈ S, a j • v j = 0) :
      ∃ b : W → K[T;T⁻¹], (∑ j ∈ S, b j • v j = 0) ∧ ∀ j ∈ S, a j = d * b j := by
    have hd (j : W) (hj : j ∈ S) : d ∣ a j :=
      (laurentParameterDifference_dvd_iff _ _).mpr (heval a ha j hj)
    let b (j : W) := if hj : j ∈ S then Classical.choose (hd j hj) else 0
    have hab (j : W) (hj : j ∈ S) : a j = d * b j := by
      simpa only [b, dite_eq_left hj] using Classical.choose_spec (hd j hj)
    refine ⟨b, hreg _ ?_, hab⟩
    rw [Finset.smul_sum, ← ha]
    exact Finset.sum_congr rfl fun j hj => by rw [smul_smul, hab j hj]
  have contradictionAtPower (m : ℕ) (a : W → K[T;T⁻¹])
      (ha : ∑ j ∈ S, a j • v j = 0) (ham : a i = d ^ m * z) : False := by
    induction m generalizing a with
    | zero =>
      have hv := heval a ha i hi
      rw [ham, pow_zero, one_mul] at hv
      exact hdz ((laurentParameterDifference_dvd_iff _ _).mpr hv)
    | succ m ih =>
      obtain ⟨b, hb, hb'⟩ := reduce a ha
      apply ih b hb
      rw [hb' i hi, pow_succ', mul_assoc] at ham
      exact mul_left_cancel₀ classicalDifference_ne_zero ham
  exact contradictionAtPower n g he hz

/-- Changing a linearly independent family by a triangular transformation
with nonzero diagonal preserves independence over a domain. -/
theorem linearIndependent_of_degree_triangular {R P : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup P] [Module R P] (v w : W → P) (d : W → ℕ) (c : W → R)
    (hv : LinearIndependent R v) (hc : ∀ i, c i ≠ 0)
    (hlower : ∀ i, w i - c i • v i ∈ Submodule.span R (v '' {j | d j < d i})) :
    LinearIndependent R w := by
  classical
  rw [linearIndependent_iff']
  intro S a he i hi
  by_contra hne
  let F := S.filter (fun j => a j ≠ 0)
  have hnonempty : F.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image F d hnonempty
  have hF : ∑ j ∈ F, a j • w j = 0 := by
    calc
      _ = ∑ j ∈ S, a j • w j := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hjF
        have hzero : a j = 0 := by
          by_contra hz
          exact hjF (Finset.mem_filter.mpr ⟨hj, hz⟩)
        simp [hzero]
      _ = 0 := he
  let T := Submodule.span R (v '' (Set.univ \ {k}))
  have hsmall (j : W) (hj : j ∈ F) : w j - c j • v j ∈ T := by
    apply Submodule.span_mono _ (hlower j)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ⟨Set.mem_univ _, ?_⟩, rfl⟩
    intro h
    have he' : x = k := Set.mem_singleton_iff.mp h
    subst x
    exact (not_lt_of_ge (hmax j hj)) hx
  have hrest : ∑ j ∈ F.erase k, a j • w j ∈ T := by
    apply T.sum_mem
    intro j hj
    obtain ⟨hn, hjF⟩ := Finset.mem_erase.mp hj
    have hjv : v j ∈ T := Submodule.subset_span ⟨j, ⟨Set.mem_univ _, hn⟩, rfl⟩
    apply T.smul_mem
    convert T.add_mem (hsmall j hjF) (T.smul_mem (c j) hjv) using 1
    exact (sub_add_cancel _ _).symm
  have hka : a k • w k ∈ T := by
    rw [← Finset.sum_erase_add F (fun j => a j • w j) hk] at hF
    rw [eq_neg_of_add_eq_zero_right hF]
    exact T.neg_mem hrest
  have hlead : (a k * c k) • v k ∈ T := by
    have hm := T.sub_mem hka (T.smul_mem (a k) (hsmall k hk))
    rwa [smul_sub, sub_sub_cancel, smul_smul] at hm
  exact (mul_ne_zero (Finset.mem_filter.mp hk).2 (hc k))
    (hv.eq_zero_of_smul_mem_span k _ hlead)

section AffineWords

variable {R I A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A term selects either a scalar or a matrix entry at each letter. Dropping any
letter puts the remainder of the expansion in the span of shorter subwords. -/
theorem affineWord_sub_mem_span_shorter (a : I × I → R) (L : Matrix I I A) (δ : R)
    (w : List (I × I)) :
    wordProduct (fun i j => algebraMap R A (a (i, j)) + δ • L i j) w -
      δ ^ w.length • wordProduct L w ∈
      Submodule.span R {x | ∃ v : List (I × I), List.Sublist v w ∧ v.length < w.length ∧ x = wordProduct L v} := by
  induction w with
  | nil => simp [wordProduct]
  | cons uv w ih =>
    let H : Matrix I I A := fun i j => algebraMap R A (a (i, j)) + δ • L i j
    let D := wordProduct H w - δ ^ w.length • wordProduct L w
    let T := Submodule.span R {x | ∃ v : List (I × I), List.Sublist v (uv :: w) ∧
      v.length < (uv :: w).length ∧ x = wordProduct L v}
    have hsmall : D ∈ T := by
      apply Submodule.span_mono _ ih
      rintro x ⟨v, hv, hlt, rfl⟩
      exact ⟨v, hv.cons _, by simpa using Nat.lt_succ_of_lt hlt, rfl⟩
    have hw : wordProduct L w ∈ T :=
      Submodule.subset_span ⟨w, List.sublist_cons_self _ _, by simp, rfl⟩
    have hmul : L uv.1 uv.2 * D ∈ T := by
      apply Submodule.span_induction (p := fun y _ => L uv.1 uv.2 * y ∈ T) ?_ ?_ ?_ ?_ ih
      · rintro x ⟨v, hv, hlt, rfl⟩
        have hsub : List.Sublist (uv :: v) (uv :: w) := hv.cons_cons _
        exact Submodule.subset_span ⟨uv :: v, hsub, by simpa using hlt, rfl⟩
      · simp
      · intro b c _ _ hb hc
        rw [mul_add]
        exact T.add_mem hb hc
      · intro c b _ hb
        rw [mul_smul_comm]
        exact T.smul_mem c hb
    have hwH : wordProduct H w ∈ T := by
      convert T.add_mem hsmall (T.smul_mem (δ ^ w.length) hw) using 1
      exact (sub_add_cancel _ _).symm
    have hdecomp : wordProduct H (uv :: w) - δ ^ (uv :: w).length • wordProduct L (uv :: w) =
        a uv • wordProduct H w + δ • (L uv.1 uv.2 * D) := by
      change (algebraMap R A (a uv) + δ • L uv.1 uv.2) * wordProduct H w -
        δ ^ (w.length + 1) • (L uv.1 uv.2 * wordProduct L w) = _
      rw [add_mul, ← Algebra.smul_def, smul_mul_assoc, pow_succ', ← smul_smul]
      dsimp only [D]
      rw [mul_sub, mul_smul_comm, smul_sub, add_sub_assoc]
    change wordProduct H (uv :: w) - _ ∈ T
    rw [hdecomp]
    exact T.add_mem (T.smul_mem _ hwH) (T.smul_mem _ hmul)

end AffineWords

section OrderedAffineWords

variable {R I A : Type*} [CommRing R] [IsDomain R] [LinearOrder I] [Ring A] [Algebra R A]

/-- Independence for the correction matrices implies independence for
their affine translates with the same scalar in every coordinate. -/
theorem linearIndependent_affineOrderedWords
    (a : I × I → R) (L : Matrix I I A) {δ : R} (hδ : δ ≠ 0)
    (hL : LinearIndependent R (fun w : OrderedWord I => wordProduct L w.val)) :
    LinearIndependent R (fun w : OrderedWord I =>
      wordProduct (fun i j => algebraMap R A (a (i, j)) + δ • L i j) w.val) := by
  apply linearIndependent_of_degree_triangular _ _ (fun w : OrderedWord I => w.val.length)
    (fun w => δ ^ w.val.length) hL (fun w => pow_ne_zero _ hδ)
  intro w
  refine Submodule.span_mono ?_ (affineWord_sub_mem_span_shorter a L δ w.val)
  rintro _ ⟨v, hv, hlt, rfl⟩
  exact ⟨⟨v, w.prop.sublist hv⟩, hlt, rfl⟩

end OrderedAffineWords

section TestRepresentations

variable {I : Type*} [LinearOrder I] [Fintype I]

private abbrev TestAlgebra (C : Type*) (I : Type*) :=
  ∀ n : ℕ, Matrix (Fin n → I) (Fin n → I) C

private def classicalEvalTests :
    TestAlgebra K[T;T⁻¹] I →ₛₗ[LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)] TestAlgebra K I where
  toFun f n := (f n).map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ))
  map_add' a b := by
    funext n x y
    simp [Matrix.map_apply, Matrix.add_apply]
  map_smul' c a := by
    funext n x y
    simp [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]

omit [Fintype I] [LinearOrder I] in
private theorem classicalEvalTests_regular (x : TestAlgebra K[T;T⁻¹] I)
    (hx : laurentParameterDifference (1 : Kˣ) • x = 0) :
    x = 0 := by
  funext n i j
  have he := congrArg (fun f : TestAlgebra K[T;T⁻¹] I => f n i j) hx
  change laurentParameterDifference (1 : Kˣ) * x n i j = 0 at he
  exact (mul_eq_zero.mp he).resolve_left classicalDifference_ne_zero

/-- Suppose a family of reflection-equation solutions is obtained from
correction matrices by adding the identity and scaling by a common nonzero
Laurent polynomial. If the corrected words specialize independently at one,
then the universal ordered words are linearly independent. -/
theorem laurentOrderedWords_linearIndependent_of_affineTests
    (L M : ∀ n : ℕ, Matrix I I (Matrix (Fin n → I) (Fin n → I) K[T;T⁻¹]))
    (hL : ∀ n, Reflection.Satisfies (standardLaurentBraid (K := K)) (L n))
    (δ : K[T;T⁻¹]) (hδ : δ ≠ 0) (hadd : ∀ n, L n = 1 + δ • M n)
    (hind : LinearIndependent K (fun w : OrderedWord I =>
      fun n => (wordProduct (M n) w.val).map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)))) :
    LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I)) := by
  let C := K[T;T⁻¹]
  let F : StandardLaurentReflection K I →ₐ[C] TestAlgebra C I :=
    AlgHom.pi fun n => Reflection.lift (standardLaurentBraid (K := K)) (L n) (hL n)
  let L' : Matrix I I (TestAlgebra C I) := fun i j n => L n i j
  let M' : Matrix I I (TestAlgebra C I) := fun i j n => M n i j
  let a : I × I → C := fun ij => if ij.1 = ij.2 then 1 else 0
  have ha : L' = (fun i j => algebraMap C (TestAlgebra C I) (a (i, j)) + δ • M' i j) := by
    apply Matrix.ext
    intro i j
    funext n
    have he := congrArg (fun X : Matrix I I (Matrix (Fin n → I) (Fin n → I) C) => X i j) (hadd n)
    change L n i j = algebraMap C _ (a (i, j)) + δ • M n i j
    simpa [Matrix.one_apply, a, apply_ite] using he
  have hf₀ (w : List (I × I)) (n : ℕ) : wordProduct M' w n = wordProduct (M n) w := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      change M n b.1 b.2 * wordProduct M' w n = M n b.1 b.2 * wordProduct (M n) w
      rw [ih]
  have hp (w : List (I × I)) :
      F (wordProduct (Reflection.generators (standardLaurentBraid (K := K))) w) = wordProduct L' w := by
    induction w with
    | nil => exact map_one F
    | cons b w ih =>
      change F (_ * wordProduct _ w) = L' b.1 b.2 * wordProduct L' w
      rw [map_mul, ih]
      congr 1
      funext n
      exact Reflection.lift_generators (standardLaurentBraid (K := K)) (L n) (hL n) b.1 b.2
  have hi : LinearIndependent C (fun w : OrderedWord I => wordProduct M' w.val) := by
    apply linearIndependent_of_classical_laurent_specialization
      (sp := classicalEvalTests) (hreg := classicalEvalTests_regular)
    convert hind using 1
    funext w n
    change (wordProduct M' w.val n).map _ = _
    rw [hf₀]
  have hj : LinearIndependent C (fun w : OrderedWord I => wordProduct L' w.val) := by
    simpa only [← ha] using linearIndependent_affineOrderedWords a M' hδ hi
  apply LinearIndependent.of_comp F.toLinearMap
  convert hj using 1
  funext w
  exact hp w.val

/-- Full classical tensor powers supply the independence hypothesis as soon as
the entries of the Laurent correction specialize to their coproduct formulas. -/
theorem laurentOrderedWords_linearIndependent_of_coproductTests [CharZero K]
    (L M : ∀ n : ℕ, Matrix I I (Matrix (Fin n → I) (Fin n → I) K[T;T⁻¹]))
    (hL : ∀ n, Reflection.Satisfies (standardLaurentBraid (K := K)) (L n))
    (δ : K[T;T⁻¹]) (hδ : δ ≠ 0) (hadd : ∀ n, L n = 1 + δ • M n)
    (heval : ∀ (n : ℕ) (i j : I),
      (M n i j).map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)) =
        ClassicalMonodromy.coproductUnit (K := K) (Finset.univ : Finset (Fin n)) (i, j)) :
    LinearIndependent K[T;T⁻¹] (laurentOrderedWords (K := K) (I := I)) := by
  refine laurentOrderedWords_linearIndependent_of_affineTests L M hL δ hδ hadd ?_
  have hw (n : ℕ) (v : List (I × I)) :
      (wordProduct (M n) v).map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)) =
        (v.map (ClassicalMonodromy.coproductUnit (K := K) (Finset.univ : Finset (Fin n)))).prod := by
    induction v with
    | nil => simp [wordProduct]
    | cons ij v ih =>
      change ((M n ij.1 ij.2) * wordProduct (M n) v).map _ =
        ClassicalMonodromy.coproductUnit (K := K) Finset.univ ij *
          (v.map (ClassicalMonodromy.coproductUnit (K := K) (Finset.univ : Finset (Fin n)))).prod
      rw [Matrix.map_mul, heval, ih]
  simp_rw [hw]
  unfold OrderedWord
  exact ClassicalMonodromy.linearIndependent_fullCoproductTests_list (K := K) (I := I)

end TestRepresentations

end

end QuantumCharacteristicIdentities.StandardPBW
