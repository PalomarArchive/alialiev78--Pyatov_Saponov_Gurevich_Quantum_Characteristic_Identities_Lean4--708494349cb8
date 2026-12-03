module

public import QuantumCharacteristicIdentities.StandardPBWSubset
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-! # Classical tensor-power words in matrix units -/

@[expose] public section

namespace QuantumCharacteristicIdentities.ClassicalMonodromy

open scoped BigOperators

variable {K I J : Type*} [CommRing K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

/-- The product tensor of site matrices on the space indexed by all words. -/
def tensorSites (M : J → Matrix I I K) : Matrix (J → I) (J → I) K :=
  Matrix.of fun u v => ∏ p, M p (u p) (v p)

omit [Fintype I] [DecidableEq J] in
@[simp] theorem tensorSites_one : tensorSites (fun _ : J => 1 : J → Matrix I I K) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [tensorSites, Matrix.one_apply]
  · obtain ⟨p, hp⟩ : ∃ p, u p ≠ v p := by
      by_contra! hn
      exact h (funext hn)
    change (∏ p, (1 : Matrix I I K) (u p) (v p)) = _
    exact (Finset.prod_eq_zero (Finset.mem_univ p)
      (Matrix.one_apply_ne hp : (1 : Matrix I I K) (u p) (v p) = 0)).trans
        (Matrix.one_apply_ne h).symm

omit [DecidableEq I] in
theorem tensorSites_mul (M N : J → Matrix I I K) :
    tensorSites M * tensorSites N = tensorSites (fun j => M j * N j) := by
  ext u v
  simp only [Matrix.mul_apply, tensorSites, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensorSites_prod {d : ℕ} (M : Fin d → J → Matrix I I K) :
    (List.ofFn fun i => tensorSites (M i)).prod =
      tensorSites (fun j => (List.ofFn fun i => M i j).prod) := by
  induction d with
  | zero => simp [List.ofFn_zero]
  | succ d ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [ih, tensorSites_mul]

private def siteFactor (p : J) (v : I × I) (j : J) : Matrix I I K :=
  if j = p then Matrix.single v.2 v.1 1 else 1

/-- The transposed matrix unit acting on one site. -/
def siteUnit (p : J) (v : I × I) : Matrix (J → I) (J → I) K :=
  tensorSites (fun j => if j = p then Matrix.single v.2 v.1 1 else 1)

omit [Fintype I] in
theorem siteUnit_apply (p : J) (a : I × I) (u v : J → I) :
    siteUnit (K := K) p a u v =
      if u p = a.2 ∧ v p = a.1 ∧ ∀ j ≠ p, u j = v j then 1 else 0 := by
  change (∏ j, (siteFactor p a j : Matrix I I K) (u j) (v j)) = _
  by_cases h : u p = a.2 ∧ v p = a.1 ∧ ∀ j ≠ p, u j = v j
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = p
    · subst j
      simp [siteFactor, h.1, h.2.1]
    · simp [siteFactor, hj, Matrix.one_apply, h.2.2 j hj]
  · rw [ite_eq_right h]
    by_cases hpair : u p = a.2 ∧ v p = a.1
    · obtain ⟨j, hj, hne⟩ : ∃ j, j ≠ p ∧ u j ≠ v j := by
        by_contra! hn
        exact h ⟨hpair.1, hpair.2, hn⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [siteFactor, hj, Matrix.one_apply_ne hne])
    · exact Finset.prod_eq_zero (Finset.mem_univ p) (by
        have hp : ¬ (a.2 = u p ∧ a.1 = v p) := fun hp => hpair ⟨hp.1.symm, hp.2.symm⟩
        simp [siteFactor, hp])

omit [Fintype I] in
/-- In auxiliary-last coordinates the transposition against the auxiliary
site has the anticipated transposed matrix-unit block. -/
theorem siteUnit_swap_snoc {n : ℕ} (p : Fin n) (a b : I) (u v : Fin n → I) :
    (if (fun j : Fin (n + 1) => (Fin.snoc u a : Fin (n + 1) → I)
      (Equiv.swap p.castSucc (Fin.last n) j)) = (Fin.snoc v b : Fin (n + 1) → I)
       then (1 : K) else 0) = siteUnit (K := K) p (a, b) u v := by
  rw [siteUnit_apply]
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrFun h (Fin.last n)
    · simpa [eq_comm] using congrFun h p.castSucc
    · intro j hj
      have hne : j.castSucc ≠ p.castSucc := by simpa using hj
      simpa [Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last j)] using congrFun h j.castSucc
  · rintro ⟨hu, hv, h⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hu
    · by_cases hi : i = p
      · subst i
        simpa using hv.symm
      · have hne : i.castSucc ≠ p.castSucc := by simpa using hi
        simpa [Equiv.swap_apply_of_ne_of_ne hne (Fin.castSucc_ne_last i)] using h i hi

/-- The matrix coefficient of the classical coproduct with active sites `S`. -/
def coproductUnit (S : Finset J) (a : I × I) : Matrix (J → I) (J → I) K :=
  ∑ p ∈ S, siteUnit p a

/-- A word in the classical coproduct matrix units. -/
def coproductWord {d : ℕ} (S : Finset J) (w : Fin d → I × I) : Matrix (J → I) (J → I) K :=
  (List.ofFn fun k => coproductUnit S (w k)).prod

/-- The summand in which each generator is assigned to a particular site. -/
def assignmentWord {d : ℕ} (w : Fin d → I × I) (a : Fin d → J) : Matrix (J → I) (J → I) K :=
  (List.ofFn fun k => siteUnit (a k) (w k)).prod

omit [DecidableEq J] in
private theorem list_prod_sum_univ {A : Type*} [Semiring A] {d : ℕ} (f : Fin d → J → A) :
    (List.ofFn fun i => ∑ j, f i j).prod = ∑ a : Fin d → J, (List.ofFn fun i => f i (a i)).prod := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, ih]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_prod_type (f := fun a : (Fin d → J) × J =>
      f 0 a.2 * (List.ofFn fun i => f i.succ (a.1 i)).prod)]
    apply Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (d + 1) => J)))
    intro a
    simp [List.ofFn_succ]

theorem coproductWord_expand {d : ℕ} (S : Finset J) (w : Fin d → I × I) :
    coproductWord (K := K) S w =
      ∑ a : Fin d → J, if ∀ i, a i ∈ S then assignmentWord w a else 0 := by
  classical
  change (List.ofFn fun i => ∑ p ∈ S, siteUnit (K := K) p (w i)).prod = _
  have hS (i : Fin d) : (∑ p ∈ S, siteUnit (K := K) p (w i)) =
      ∑ p, if p ∈ S then siteUnit (K := K) p (w i) else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hS]
  rw [list_prod_sum_univ]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∀ i, a i ∈ S
  · simp [h, assignmentWord]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hm : 0 ∈ List.ofFn fun k => if a k ∈ S then siteUnit (K := K) (a k) (w k) else 0 := by
      rw [List.mem_ofFn]
      exact ⟨i, by simp [hi]⟩
    rw [List.prod_eq_zero hm, ite_eq_right (fun he => hi (he i))]

private theorem list_prod_single_site {G : Type*} [Monoid G] {d : ℕ} (i : Fin d) (x : G) :
    (List.ofFn fun k : Fin d => if k = i then x else 1).prod = x := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp [List.ofFn_succ]
    | succ i => simp [List.ofFn_succ, ih i, (Fin.succ_ne_zero i).symm]

theorem assignmentWord_of_equiv {d : ℕ} (w : Fin d → I × I) (e : Fin d ≃ J) :
    assignmentWord (K := K) w e =
      tensorSites (fun p => Matrix.single (w (e.symm p)).2 (w (e.symm p)).1 1) := by
  unfold assignmentWord siteUnit
  rw [tensorSites_prod]
  congr 1
  funext p
  have ht (i : Fin d) : p = e i ↔ i = e.symm p :=
    ⟨fun h => e.injective (h.symm.trans (e.apply_symm_apply p).symm), fun h => by rw [h, e.apply_symm_apply]⟩
  simp_rw [ht]
  have h (i : Fin d) :
      (if i = e.symm p then Matrix.single (w i).2 (w i).1 (1 : K) else 1) =
        if i = e.symm p then Matrix.single (w (e.symm p)).2 (w (e.symm p)).1 (1 : K) else 1 := by
    split <;> simp_all
  simp_rw [h, list_prod_single_site]

/-- The alternating combination over the active sites isolates all-site terms. -/
noncomputable def topCoproductWord {d : ℕ} (w : Fin d → I × I) : Matrix (J → I) (J → I) K :=
  ∑ S ∈ (Finset.univ : Finset J).powerset, (-1 : K) ^ (Fintype.card J - S.card) • coproductWord S w

open Classical in
theorem topCoproductWord_eq_sum_surjective {d : ℕ} (w : Fin d → I × I) :
    topCoproductWord (K := K) (J := J) w =
      ∑ a : Fin d → J, if Function.Surjective a then assignmentWord w a else 0 := by
  unfold topCoproductWord
  have hS (a : Fin d → J) (S : Finset J) : (∀ i, a i ∈ S) ↔ Finset.univ.image a ⊆ S := by
    simp [Finset.image_subset_iff]
  simp_rw [coproductWord_expand, hS]
  exact StandardPBW.sum_subset_smul_assignments (R := K) Finset.univ (assignmentWord w)

theorem topCoproductWord_eq_zero_of_lt {d : ℕ} (w : Fin d → I × I) (h : d < Fintype.card J) :
    topCoproductWord (K := K) (J := J) w = 0 := by
  classical
  rw [topCoproductWord_eq_sum_surjective]
  have hsurj (a : Fin d → J) : ¬ Function.Surjective a := by
    intro ha
    exact h.not_ge (by simpa using Fintype.card_le_of_surjective a ha)
  simp [hsurj]

theorem topCoproductWord_eq_sum_perm {d : ℕ} (w : Fin d → I × I) :
    topCoproductWord (K := K) (J := Fin d) w =
      ∑ e : Equiv.Perm (Fin d), assignmentWord w e := by
  classical
  rw [topCoproductWord_eq_sum_surjective, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun e _ => (e : Fin d → Fin d)) ?_ ?_ ?_ ?_
  · intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.surjective⟩
  · intro e₁ _ e₂ _ h
    exact Equiv.ext fun i => congrFun h i
  · intro a ha
    have hb := (Fintype.bijective_iff_surjective_and_card a).2 ⟨(Finset.mem_filter.mp ha).2, rfl⟩
    exact ⟨Equiv.ofBijective a hb, Finset.mem_univ _, rfl⟩
  · intro e _
    rfl

theorem assignmentWord_apply_target {d : ℕ} (w v : Fin d → I × I) (e : Equiv.Perm (Fin d)) :
    assignmentWord (K := K) w e (fun i => (v i).2) (fun i => (v i).1) =
      if v = w ∘ e.symm then 1 else 0 := by
  classical
  rw [assignmentWord_of_equiv]
  change (∏ p, Matrix.single (w (e.symm p)).2 (w (e.symm p)).1 (1 : K) (v p).2 (v p).1) = _
  by_cases h : v = w ∘ e.symm
  · subst v
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ w (e.symm i) := by
      by_contra! hh
      exact h (funext hh)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Matrix.single_apply, ite_eq_right]
    exact fun hh => hi (Prod.ext hh.2.symm hh.1.symm)

section OrderedWords

variable [LinearOrder I]

/-- Words with nondecreasing letters in row-column order. -/
abbrev OrderedTensorWord (I : Type*) [LinearOrder I] (d : ℕ) :=
  {w : Fin d → I × I // (List.ofFn w).Pairwise (fun a b => toLex a ≤ toLex b)}

omit [Fintype I] [DecidableEq I] in
private theorem orderedWord_eq_of_perm {d : ℕ} {w v : OrderedTensorWord I d}
    (e : Equiv.Perm (Fin d)) (h : v.1 = w.1 ∘ e.symm) : v = w := by
  have hp : List.Perm (List.ofFn v.1) (List.ofFn w.1) := by
    rw [h]
    exact Equiv.Perm.ofFn_comp_perm (e.symm : Equiv.Perm (Fin d)) w.1
  apply Subtype.ext
  apply List.ofFn_injective
  have : Std.Antisymm (fun a b : I × I => toLex a ≤ toLex b) :=
    ⟨fun a b hab hba => toLex.injective (le_antisymm hab hba)⟩
  exact hp.eq_of_pairwise' v.2 w.2

private theorem topCoproductWord_apply_ordered_ne {d : ℕ} (v w : OrderedTensorWord I d)
    (h : v ≠ w) :
    topCoproductWord (K := K) (J := Fin d) w.1 (fun i => (v.1 i).2) (fun i => (v.1 i).1) = 0 := by
  classical
  rw [topCoproductWord_eq_sum_perm]
  simp only [Matrix.sum_apply, assignmentWord_apply_target]
  exact Finset.sum_eq_zero fun e _ => ite_eq_right (fun he => h (orderedWord_eq_of_perm e he))

private theorem topCoproductWord_apply_ordered_self_ne_zero [CharZero K] {d : ℕ}
    (w : OrderedTensorWord I d) :
    topCoproductWord (K := K) (J := Fin d) w.1 (fun i => (w.1 i).2) (fun i => (w.1 i).1) ≠ 0 := by
  classical
  rw [topCoproductWord_eq_sum_perm]
  simp only [Matrix.sum_apply, assignmentWord_apply_target]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨Equiv.refl _, by simp⟩)

/-- In characteristic zero the highest-site parts of fixed-length ordered
words are linearly independent. -/
theorem linearIndependent_topCoproductWord [IsDomain K] [CharZero K] (d : ℕ) :
    LinearIndependent K (fun w : OrderedTensorWord I d => topCoproductWord (K := K) (J := Fin d) w.1) := by
  classical
  rw [linearIndependent_iff']
  intro S c h v hv
  have he := congrArg (Matrix.entryLinearMap K K (fun i => (v.1 i).2) (fun i => (v.1 i).1)) h
  simp only [map_sum, map_smul, map_zero, Matrix.entryLinearMap_apply, smul_eq_mul] at he
  rw [Finset.sum_eq_single_of_mem v hv (fun w _ hn => by
    rw [topCoproductWord_apply_ordered_ne v w hn.symm, mul_zero])] at he
  exact (mul_eq_zero.mp he).resolve_right (topCoproductWord_apply_ordered_self_ne_zero v)

/-- Allow all finite lengths of ordered words. -/
abbrev OrderedTensorWords (I : Type*) [LinearOrder I] := Σ d : ℕ, OrderedTensorWord I d

/-- Test an ordered word on every finite set of active tensor sites. -/
def coproductTests (w : OrderedTensorWords I) (m : ℕ) (S : Finset (Fin m)) :
    Matrix (Fin m → I) (Fin m → I) K := coproductWord S w.2.1

private theorem topCoproductWord_apply_shorter_or_different (v w : OrderedTensorWords I)
    (hLe : w.1 ≤ v.1) (hNe : w ≠ v) :
    topCoproductWord (K := K) (J := Fin v.1) w.2.1
      (fun i => (v.2.1 i).2) (fun i => (v.2.1 i).1) = 0 := by
  rcases lt_or_eq_of_le hLe with h | h
  · rw [topCoproductWord_eq_zero_of_lt _ (by simpa using h), Matrix.zero_apply]
  · rcases v with ⟨d, v⟩
    rcases w with ⟨m, w⟩
    change m = d at h
    subst m
    exact topCoproductWord_apply_ordered_ne v w (fun he =>
      hNe (congrArg (fun a : OrderedTensorWord I d => Sigma.mk d a) he.symm))

/-- All ordered words are separated by the classical coproduct tests.
In a finite relation the largest occupied length can be detected independently. -/
theorem linearIndependent_coproductTests [IsDomain K] [CharZero K] :
    LinearIndependent K (coproductTests (K := K) (I := I)) := by
  classical
  rw [linearIndependent_iff']
  intro S c h w hw
  by_contra hn
  let F := S.filter fun a => c a ≠ 0
  have hF : F.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hn⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image F Sigma.fst hF
  have ht (U : Finset (Fin v.1)) :
      ∑ a ∈ S, c a • coproductWord (K := K) U a.2.1 = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, coproductTests] using
      congrArg (fun f => f v.1 U) h
  have htop : ∑ a ∈ S, c a • topCoproductWord (K := K) (J := Fin v.1) a.2.1 = 0 := by
    simp only [topCoproductWord, Finset.smul_sum, smul_comm (c _)]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, ht, smul_zero, Finset.sum_const_zero]
  have htopF : ∑ a ∈ F, c a • topCoproductWord (K := K) (J := Fin v.1) a.2.1 = 0 := by
    calc
      _ = ∑ a ∈ S, c a • topCoproductWord (K := K) (J := Fin v.1) a.2.1 := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro a ha hnot
        have hc : c a = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨ha, hne⟩)
        simp [hc]
      _ = 0 := htop
  have he := congrArg (Matrix.entryLinearMap K K (fun i => (v.2.1 i).2) (fun i => (v.2.1 i).1)) htopF
  simp only [map_sum, map_smul, map_zero, Matrix.entryLinearMap_apply, smul_eq_mul] at he
  rw [Finset.sum_eq_single_of_mem v hv (fun a ha hne => by
    rw [topCoproductWord_apply_shorter_or_different v a (hmax a ha) hne, mul_zero])] at he
  exact (Finset.mem_filter.mp hv).2
    ((mul_eq_zero.mp he).resolve_right (topCoproductWord_apply_ordered_self_ne_zero v.2))

/-- The same ordered-word tests indexed by lists, as used in the spanning argument. -/
theorem linearIndependent_coproductTests_list [IsDomain K] [CharZero K] :
    LinearIndependent K (fun w : {w : List (I × I) // w.Pairwise (fun a b => toLex a ≤ toLex b)} =>
      fun (m : ℕ) (S : Finset (Fin m)) => (w.1.map (coproductUnit (K := K) S)).prod) := by
  let g : {w : List (I × I) // w.Pairwise (fun a b => toLex a ≤ toLex b)} → OrderedTensorWords I :=
    fun w => ⟨w.1.length, ⟨w.1.get, by simpa only [List.ofFn_get] using w.2⟩⟩
  have hg : Function.Injective g := by
    intro v w h
    apply Subtype.ext
    have he := congrArg (fun z : OrderedTensorWords I => List.ofFn z.2.1) h
    simpa only [g, List.ofFn_get] using he
  convert (linearIndependent_coproductTests (K := K) (I := I)).comp g hg using 1
  funext w m S
  simp only [coproductTests, Function.comp_apply, g, coproductWord,
    List.ofFn_comp' _ (coproductUnit (K := K) S), List.ofFn_get]

end OrderedWords

end QuantumCharacteristicIdentities.ClassicalMonodromy
