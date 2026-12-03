module

public import QuantumCharacteristicIdentities.StandardProjector
public import QuantumCharacteristicIdentities.TopTrace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Standard braidings on tensor powers with matrix coefficients

Splitting off the first coordinate gives the convention used by the
matrix-word proofs of the Newton identities and the characteristic equation.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [Fintype ι] [LinearOrder ι]

/-- Split the first coordinate from a nonempty tensor word. -/
def tensorHeadEquiv (n : ℕ) : (Fin (n+1) → ι) ≃ ι × (Fin n → ι) :=
  (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).symm

/-- Transport endomorphisms to first-coordinate-split matrices and extend scalars. -/
noncomputable def tensorMatrixHom (n : ℕ) :
    Module.End K ((Fin (n+1) → ι) → K) →ₐ[K] Matrix (ι × (Fin n → ι)) (ι × (Fin n → ι)) A :=
  (Algebra.ofId K A).mapMatrix.comp
    ((Matrix.reindexAlgEquiv K K (tensorHeadEquiv n)).toAlgHom.comp
      LinearMap.toMatrixAlgEquiv'.toAlgHom)

@[simp] theorem tensorMatrixHom_apply (n : ℕ) (F : Module.End K ((Fin (n+1) → ι) → K))
    (a b : ι × (Fin n → ι)) :
    (tensorMatrixHom (A := A) n F) a b =
      algebraMap K A (F (Pi.single (Fin.cons b.1 b.2) 1) (Fin.cons a.1 a.2)) := by
  simp only [tensorMatrixHom, AlgHom.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
    AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    LinearMap.toMatrixAlgEquiv'_apply, tensorHeadEquiv, Equiv.symm_symm, Fin.consEquiv, Equiv.coe_fn_mk,
    Algebra.ofId_apply]

/-- The matrix word uses `L` as its zeroth letter and the adjacent braidings
as its positive-index letters. -/
noncomputable def standardMatrixWord (q : K) (n : ℕ) (L : Matrix ι ι A) :
    (i : ℕ) → Matrix (ι × (Fin n → ι)) (ι × (Fin n → ι)) A :=
  fun i => Nat.casesOn i (Trace.liftFirst L)
    (fun k => tensorMatrixHom n (standardAdjacent q (n+1) k))

@[simp] theorem standardMatrixWord_zero (q : K) (n : ℕ) (L : Matrix ι ι A) :
    standardMatrixWord q n L 0 = Trace.liftFirst L := rfl

@[simp] theorem standardMatrixWord_succ (q : K) (n : ℕ) (L : Matrix ι ι A) (i : ℕ) :
    standardMatrixWord q n L (i+1) = tensorMatrixHom n (standardAdjacent q (n+1) i) := rfl

/-- Every standard matrix-word letter is natural under a change of coefficient algebra. -/
theorem standardMatrixWord_map {B : Type*} [Ring B] [Algebra K B]
    (q : K) (n : ℕ) (L : Matrix ι ι A) (f : A →ₐ[K] B) (i : ℕ) :
    (standardMatrixWord q n L i).map f = standardMatrixWord q n (L.map f) i := by
  cases i with
  | zero =>
    ext a b
    by_cases h : a.2 = b.2 <;> simp [Trace.liftFirst, h]
  | succ i =>
    ext a b
    simp only [Matrix.map_apply, standardMatrixWord_succ, tensorMatrixHom_apply, AlgHom.commutes]

theorem standardMatrixWord_quad (q : K) (hq : q ≠ 0) (n : ℕ) (L : Matrix ι ι A)
    (i : ℕ) (hi : 0 < i) (hn : i < n+1) :
    standardMatrixWord q n L i * standardMatrixWord q n L i =
      1 + (q - q⁻¹) • standardMatrixWord q n L i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  change i + 1 < n+1 at hn
  have h := standardLeg_hecke (ι := ι) q (⟨i, by omega⟩ : Fin (n+1)) ⟨i + 1, hn⟩ hq
  simpa only [standardMatrixWord_succ, standardAdjacent, dite_eq_left hn, map_mul, map_smul,
    map_add, map_one] using congrArg (tensorMatrixHom (ι := ι) (A := A) n) h

theorem standardMatrixWord_braid (q : K) (hq : q ≠ 0) (n : ℕ) (L : Matrix ι ι A)
    (i : ℕ) (hi : 0 < i) (hn : i + 1 < n+1) :
    standardMatrixWord q n L i * standardMatrixWord q n L (i+1) * standardMatrixWord q n L i =
      standardMatrixWord q n L (i+1) * standardMatrixWord q n L i * standardMatrixWord q n L (i+1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  change i + 1 + 1 < n+1 at hn
  have hi₁ : i + 1 < n+1 := by omega
  let a : Fin (n+1) := ⟨i, by omega⟩
  let b : Fin (n+1) := ⟨i+1, hi₁⟩
  let c : Fin (n+1) := ⟨i+1+1, hn⟩
  have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; dsimp [a, b] at hv; omega
  have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
  have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [b, c] at hv; omega
  have h := standardLeg_braid (ι := ι) q hq hab hac hbc
  simpa only [standardMatrixWord_succ, standardAdjacent, dite_eq_left hi₁, dite_eq_left hn, map_mul, a, b, c]
    using congrArg (tensorMatrixHom (ι := ι) (A := A) n) h


/-- The matrix of the standard top antisymmetrizer is the outer product
of the epsilon vector and its normalized covector. -/
theorem standardMatrixWord_top_eq (q : K) (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n+1)) (Fin (n+1)) A) (hdiag : q + q⁻¹ ≠ 0)
    (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    let u := fun p : Fin (n+1) × (Fin n → Fin (n+1)) => tensorEpsilon q (Fin.cons p.1 p.2)
    let v := fun p : Fin (n+1) × (Fin n → Fin (n+1)) =>
      tensorEpsilonCovector q (n+1) (Fin.cons p.1 p.2)
    (Trace.scalarColumn u * Trace.scalarRow v : Matrix _ _ A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • standardMatrixWord q n L (k+1)) (q ^ 2) (n+1) := by
  dsimp only
  let f := tensorMatrixHom (ι := Fin (n+1)) (A := A) (K := K) n
  have hmap : f (standardProjector q (n+1)) =
      Hecke.antisymmetrizer (fun k => (-q : K) • standardMatrixWord q n L (k+1)) (q ^ 2) (n+1) := by
    rw [standardProjector, Hecke.paperProjector, Hecke.antisymmetrizer_map]
    simp only [map_smul, standardMatrixWord_succ, f]
  rw [← hmap]
  unfold f tensorMatrixHom
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    standardProjector_top_toMatrix q hq (n+1) hdiag hn]
  ext a b
  simp [Trace.scalarColumn, Trace.scalarRow, Matrix.mul_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, tensorHeadEquiv, standardTopSignProjector,
    Matrix.vecMulVec, Fin.consEquiv, ← map_mul]

/-- Split the first two coordinates, then reattach the second to give a single first-coordinate split. -/
def tensorTwoHeadEquiv (n : ℕ) : (ι × ι) × (Fin n → ι) ≃ ι × (Fin (n+1) → ι) :=
  (Equiv.prodAssoc ι ι (Fin n → ι)).trans ((Equiv.refl ι).prodCongr (tensorHeadEquiv n).symm)

omit [Fintype ι] [LinearOrder ι] in
private theorem swapTensor_doubleCons (n : ℕ) (a b : ι) (w : Fin n → ι) :
    swapTensor 0 (Fin.succ (0 : Fin (n+1))) (Fin.cons a (Fin.cons b w)) =
      Fin.cons b (Fin.cons a w) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simp
  · simp
  · rw [swapTensor_other (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))]
    rfl

private theorem standardAdjacent_firstCons (q : K) (n : ℕ) (f : (Fin (n+2) → ι) → K)
    (a b : ι) (w : Fin n → ι) :
    standardAdjacent q (n+2) 0 f (Fin.cons a (Fin.cons b w)) =
      (standardR q).mulVec (fun p => f (Fin.cons p.1 (Fin.cons p.2 w))) (a,b) := by
  simp only [standardAdjacent, Nat.zero_add, dite_eq_left (show 1 < n+2 by omega), standardLeg_apply]
  change StandardBraid.swapWeight q a b * f (swapTensor 0 (Fin.succ (0 : Fin (n+1)))
      (Fin.cons a (Fin.cons b w))) + StandardBraid.diagWeight q a b * f (Fin.cons a (Fin.cons b w)) = _
  rw [swapTensor_doubleCons, standardR_mulVec_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [StandardBraid.swapWeight, StandardBraid.diagWeight, h, h.ne]
  · simp [StandardBraid.swapWeight, StandardBraid.diagWeight]
  · simp [StandardBraid.swapWeight, StandardBraid.diagWeight, h.ne.symm, h.not_gt]

/-- The first standard braid acts on the first pair and leaves the rest fixed. -/
theorem standardMatrixWord_one_reindex (q : K) (n : ℕ) (L : Matrix ι ι A) :
    standardMatrixWord q (n+1) L 1 =
      Matrix.reindexAlgEquiv K A (tensorTwoHeadEquiv n)
        (Trace.liftFirst (Reflection.scalarMatrix (A := A) (standardR q)) :
          Matrix ((ι × ι) × (Fin n → ι)) ((ι × ι) × (Fin n → ι)) A) := by
  ext ⟨a, w⟩ ⟨b, v⟩
  rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail v]
  simp only [standardMatrixWord_succ, tensorMatrixHom_apply, standardAdjacent_firstCons,
    standardR_mulVec_apply, Pi.single_apply, Fin.cons_inj, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, tensorTwoHeadEquiv, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    tensorHeadEquiv, Equiv.prodAssoc_symm_apply,
    Trace.liftFirst, Reflection.scalarMatrix, Matrix.map_apply, standardR_apply, Prod.mk.injEq]
  by_cases h : Fin.tail w = Fin.tail v
  · simp only [h, and_true, map_add]
    by_cases hs : a = v 0 ∧ w 0 = b
    · obtain ⟨ha, hb⟩ := hs
      rw [← ha, ← hb]
      rcases lt_trichotomy a (w 0) with h₀ | h₀ | h₀
      · simp [h₀, h₀.ne, h₀.ne.symm]
      · simp [h₀]
      · simp [h₀.ne, h₀.ne.symm]
    · have hs' : ¬(w 0 = b ∧ a = v 0) := fun h => hs h.symm
      by_cases hd : a = b ∧ w 0 = v 0
      · obtain ⟨ha, hb⟩ := hd
        rw [← ha, ← hb] at hs hs' ⊢
        rcases lt_trichotomy a (w 0) with h₀ | h₀ | h₀
        · simp [h₀, h₀.ne, h₀.ne.symm]
        · simp [h₀] at hs
        · simp [h₀.ne, h₀.ne.symm, h₀.not_gt]
      · split <;> rename_i h₀
        · simp [hd, hs]
        · by_cases hlt : a < w 0 <;> simp [hlt, hd, hs]
  · simp [h]

private theorem standardMatrixWord_zero_reindex (q : K) (n : ℕ) (L : Matrix ι ι A) :
    standardMatrixWord q (n+1) L 0 =
      Matrix.reindexAlgEquiv K A (tensorTwoHeadEquiv n)
        (Trace.liftFirst (Reflection.firstLeg L) :
          Matrix ((ι × ι) × (Fin n → ι)) ((ι × ι) × (Fin n → ι)) A) := by
  ext ⟨a, w⟩ ⟨b, v⟩
  rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail v]
  simp only [standardMatrixWord_zero, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, tensorTwoHeadEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, tensorHeadEquiv,
    Equiv.prodAssoc_symm_apply,
    Trace.liftFirst, Reflection.firstLeg, Fin.cons_inj]
  by_cases h : Fin.tail w = Fin.tail v <;> simp [h]

/-- The reflection equation is preserved by tensoring with all remaining positions. -/
theorem standardMatrixWord_reflection (q : K) (n : ℕ) (L : Matrix ι ι A)
    (h : Reflection.Satisfies (standardR q) L) (hn : 1 < n+1) :
    standardMatrixWord q n L 1 * standardMatrixWord q n L 0 * standardMatrixWord q n L 1 *
      standardMatrixWord q n L 0 = standardMatrixWord q n L 0 * standardMatrixWord q n L 1 *
        standardMatrixWord q n L 0 * standardMatrixWord q n L 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [standardMatrixWord_zero_reindex, standardMatrixWord_one_reindex, ← map_mul, ← Trace.liftFirst_mul]
  exact congrArg (fun M => Matrix.reindexAlgEquiv K A (tensorTwoHeadEquiv n)
    (Trace.liftFirst M : Matrix ((ι × ι) × (Fin n → ι)) ((ι × ι) × (Fin n → ι)) A)) h

omit [Fintype ι] [LinearOrder ι] in
private theorem swapTensor_succ_cons {n : ℕ} (i j : Fin n) (a : ι) (w : Fin n → ι) :
    swapTensor i.succ j.succ (Fin.cons a w) = Fin.cons a (swapTensor i j w) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · exact swapTensor_other (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm _
  · by_cases hi : k = i <;> by_cases hj : k = j <;> simp [swapTensor, Equiv.swap_apply_def, hi, hj]

omit [Fintype ι] in
private theorem standardAdjacent_succ_cons (q : K) (n i : ℕ) (f : (Fin (n+1) → ι) → K)
    (a : ι) (w : Fin n → ι) :
    standardAdjacent q (n+1) (i+1) f (Fin.cons a w) =
      standardAdjacent q n i (fun v => f (Fin.cons a v)) w := by
  have hi : i + 1 + 1 < n+1 ↔ i + 1 < n := by omega
  by_cases h : i + 1 < n
  · simp only [standardAdjacent, dite_eq_left h, dite_eq_left (hi.mpr h), standardLeg_apply]
    change StandardBraid.swapWeight q (w ⟨i, by omega⟩) (w ⟨i+1, h⟩) *
      f (swapTensor (Fin.succ (⟨i, by omega⟩ : Fin n)) (Fin.succ (⟨i+1, h⟩ : Fin n))
        (Fin.cons a w)) + StandardBraid.diagWeight q (w ⟨i, by omega⟩) (w ⟨i+1, h⟩) * f (Fin.cons a w) = _
    rw [swapTensor_succ_cons]
  · simp [standardAdjacent, h, mt hi.mp h]

/-- A later standard braid acts on the tail and leaves the first coordinate fixed. -/
theorem standardMatrixWord_later_apply (q : K) (n i : ℕ) (L : Matrix ι ι A)
    (a b : ι) (t s : Fin n → ι) :
    standardMatrixWord q n L (i+2) (a,t) (b,s) =
      if a = b then algebraMap K A (LinearMap.toMatrixAlgEquiv' (standardAdjacent q n i) t s) else 0 := by
  rw [show i+2 = (i+1)+1 from rfl, standardMatrixWord_succ, tensorMatrixHom_apply,
    standardAdjacent_succ_cons, LinearMap.toMatrixAlgEquiv'_apply]
  by_cases h : a = b
  · have he : (fun v : Fin n → ι => (Pi.single (Fin.cons b s) 1 : (Fin (n+1) → ι) → K) (Fin.cons a v)) = Pi.single s 1 := by
      funext v
      simp [Pi.single_apply, Fin.cons_inj, h]
    rw [he, ite_eq_left h]
  · have he : (fun v : Fin n → ι => (Pi.single (Fin.cons b s) 1 : (Fin (n+1) → ι) → K) (Fin.cons a v)) = 0 := by
      funext v
      simp [Fin.cons_inj, h]
    rw [he, map_zero, Pi.zero_apply, map_zero, ite_eq_right h]

private theorem standardMatrixWord_later_commute_first (q : K) (n i : ℕ) (L : Matrix ι ι A) :
    Commute (standardMatrixWord q n L 0) (standardMatrixWord q n L (i+2)) := by
  show standardMatrixWord q n L 0 * standardMatrixWord q n L (i+2) =
    standardMatrixWord q n L (i+2) * standardMatrixWord q n L 0
  ext ⟨a,t⟩ ⟨b,s⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, standardMatrixWord_zero, Trace.liftFirst,
    standardMatrixWord_later_apply, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Algebra.commutes _ _).symm

/-- Braid generators at separated positions commute, including an `L` in the first position. -/
theorem standardMatrixWord_distant (q : K) (n : ℕ) (L : Matrix ι ι A)
    (i j : ℕ) (hij : i+1 < j) (hj : j < n+1) :
    Commute (standardMatrixWord q n L i) (standardMatrixWord q n L j) := by
  cases i with
  | zero =>
    obtain ⟨j, hj'⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [hj', Nat.add_comm]
    exact standardMatrixWord_later_commute_first q n j L
  | succ i =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hi : i + 1 < n+1 := by omega
    have hj' : j + 1 < n+1 := hj
    let a : Fin (n+1) := ⟨i, by omega⟩
    let b : Fin (n+1) := ⟨i+1, hi⟩
    let c : Fin (n+1) := ⟨j, by omega⟩
    let d : Fin (n+1) := ⟨j+1, hj'⟩
    have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [a, c] at hv; omega
    have had : a ≠ d := by intro h; have hv := congrArg Fin.val h; dsimp [a, d] at hv; omega
    have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; dsimp [b, c] at hv; omega
    have hbd : b ≠ d := by intro h; have hv := congrArg Fin.val h; dsimp [b, d] at hv; omega
    have h := standardLeg_commute (ι := ι) q hac had hbc hbd
    simpa only [standardMatrixWord_succ, standardAdjacent, dite_eq_left hi, dite_eq_left hj', a, b, c, d]
      using h.map (tensorMatrixHom (ι := ι) (A := A) n)

/-- The standard generators, in the `-qR` normalization and with matrix coefficients. -/
noncomputable def standardMatrixSystem (q : K) (hq : q ≠ 0) (n : ℕ) (L : Matrix ι ι A) :
    Hecke.System K (Matrix (ι × (Fin n → ι)) (ι × (Fin n → ι)) A) (q ^ 2) n :=
  Hecke.System.ofBraid q hq (fun k => standardMatrixWord q n L (k+1))
    (fun k hk => standardMatrixWord_quad q hq n L (k+1) (by omega) (by omega))
    (fun k hk => standardMatrixWord_braid q hq n L (k+1) (by omega) (by omega))
    (fun i j hij hj => standardMatrixWord_distant q n L (i+1) (j+1) (by omega) (by omega))

@[simp] theorem standardMatrixSystem_T (q : K) (hq : q ≠ 0) (n : ℕ) (L : Matrix ι ι A) (i : ℕ) :
    (standardMatrixSystem q hq n L).T i = (-q : K) • standardMatrixWord q n L (i+1) := rfl

theorem standardMatrixSystem_commute_first (q : K) (hq : q ≠ 0) (n : ℕ) (L : Matrix ι ι A)
    (i : ℕ) (hi : 0 < i) (hn : i < n) :
    Commute ((standardMatrixSystem q hq n L).T i) (Trace.liftFirst L) := by
  have h := (standardMatrixWord_distant q n L 0 (i+1) (by omega) (by omega)).symm.eq
  rw [standardMatrixWord_zero] at h
  change _ * _ = _ * _
  rw [standardMatrixSystem_T, Matrix.smul_mul, Matrix.mul_smul, h]

theorem standardMatrixSystem_reflection (q : K) (hq : q ≠ 0) (n : ℕ) (L : Matrix ι ι A)
    (h : Reflection.Satisfies (standardR q) L) :
    (standardMatrixSystem q hq n L).T 0 * Trace.liftFirst L * (standardMatrixSystem q hq n L).T 0 *
      Trace.liftFirst L = Trace.liftFirst L * (standardMatrixSystem q hq n L).T 0 *
        Trace.liftFirst L * (standardMatrixSystem q hq n L).T 0 := by
  simp only [standardMatrixSystem_T, Nat.zero_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  cases n with
  | zero =>
    simp [standardAdjacent]
  | succ n =>
    have he := standardMatrixWord_reflection q (n+1) L h (by omega)
    rw [standardMatrixWord_zero] at he
    rw [he]

end QuantumCharacteristicIdentities
