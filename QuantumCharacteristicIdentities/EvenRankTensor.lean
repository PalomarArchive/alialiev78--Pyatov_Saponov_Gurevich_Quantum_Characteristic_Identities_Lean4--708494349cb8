module

public import QuantumCharacteristicIdentities.EvenRank
public import QuantumCharacteristicIdentities.FusedWordBridge
public import QuantumCharacteristicIdentities.EvenRankDimension

/-! Tensor placements for a generic closed Hecke symmetry. -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped Kronecker

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Lift a matrix by adjoining fixed tensor positions on its right. -/
def tensorRightLift (a b : ℕ) :
    Matrix (Fin a → I) (Fin a → I) K →ₐ[K] Matrix (Fin (a + b) → I) (Fin (a + b) → I) K where
  toFun M := Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) (M ⊗ₖ (1 : Matrix _ _ K))
  map_zero' := by rw [Matrix.zero_kronecker, map_zero]
  map_add' M N := by rw [Matrix.add_kronecker, map_add]
  map_one' := by rw [Matrix.one_kronecker_one, map_one]
  map_mul' M N := by rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]

/-- Lift a matrix by adjoining fixed tensor positions on its left. -/
def tensorLeftLift (a b : ℕ) :
    Matrix (Fin b → I) (Fin b → I) K →ₐ[K] Matrix (Fin (a + b) → I) (Fin (a + b) → I) K where
  toFun M := Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) ((1 : Matrix _ _ K) ⊗ₖ M)
  map_zero' := by rw [Matrix.kronecker_zero, map_zero]
  map_add' M N := by rw [Matrix.kronecker_add, map_add]
  map_one' := by rw [Matrix.one_kronecker_one, map_one]
  map_mul' M N := by rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]

theorem tensorRightLift_apply {a b : ℕ} (M : Matrix (Fin a → I) (Fin a → I) K)
    (u v : Fin a → I) (s t : Fin b → I) :
    tensorRightLift a b M (Fin.append u s) (Fin.append v t) =
      M u v * (1 : Matrix (Fin b → I) (Fin b → I) K) s t := by
  change Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) _
    ((Fin.appendEquiv a b) (u, s)) ((Fin.appendEquiv a b) (v, t)) = _
  simp [Matrix.coe_reindexAlgEquiv]

theorem tensorLeftLift_apply {a b : ℕ} (M : Matrix (Fin b → I) (Fin b → I) K)
    (u v : Fin a → I) (s t : Fin b → I) :
    tensorLeftLift a b M (Fin.append u s) (Fin.append v t) =
      (1 : Matrix (Fin a → I) (Fin a → I) K) u v * M s t := by
  change Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) _
    ((Fin.appendEquiv a b) (u, s)) ((Fin.appendEquiv a b) (v, t)) = _
  simp [Matrix.coe_reindexAlgEquiv]

/-- Operators supported in the two disjoint tensor blocks commute. -/
theorem tensorLifts_commute (a b : ℕ)
    (P : Matrix (Fin a → I) (Fin a → I) K) (Q : Matrix (Fin b → I) (Fin b → I) K) :
    Commute (tensorRightLift a b P) (tensorLeftLift a b Q) := by
  change Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) (P ⊗ₖ 1) *
    Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) (1 ⊗ₖ Q) = _
  change _ = Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) (1 ⊗ₖ Q) *
    Matrix.reindexAlgEquiv K K (Fin.appendEquiv a b) (P ⊗ₖ 1)
  rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]

omit [Fintype I] [DecidableEq I] in
private theorem append_agree_left {a b i : ℕ} (hi : i + 1 < a)
    (u v : Fin a → I) (s t : Fin b → I) :
    wordAgreeExceptPair i (Fin.append u s) (Fin.append v t) ↔
      wordAgreeExceptPair i u v ∧ s = t := by
  constructor
  · intro h
    refine ⟨fun j hj hk => ?_, ?_⟩
    · simpa only [Fin.append_left] using h (Fin.castAdd b j) hj hk
    · funext j
      simpa only [Fin.append_right] using h (Fin.natAdd a j) (by simp; omega) (by simp; omega)
  · rintro ⟨h, rfl⟩ j hj hk
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j hj hk
    · simpa only [Fin.append_left, Fin.val_castAdd] using h x
    · intro _ _
      simp

omit [Fintype I] [DecidableEq I] in
private theorem append_agree_right {a b i : ℕ} (_hi : i + 1 < b)
    (u v : Fin a → I) (s t : Fin b → I) :
    wordAgreeExceptPair (a + i) (Fin.append u s) (Fin.append v t) ↔
      u = v ∧ wordAgreeExceptPair i s t := by
  constructor
  · intro h
    refine ⟨?_, fun j hj hk => ?_⟩
    · funext j
      simpa only [Fin.append_left] using h (Fin.castAdd b j) (by simp; omega) (by simp; omega)
    · simpa only [Fin.append_right] using h (Fin.natAdd a j) (by simp [hj]) (by simpa [Nat.add_assoc] using hk)
  · rintro ⟨rfl, h⟩ j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) j
    · intro _ _
      simp
    · intro hx hy
      simpa only [Fin.append_right] using h x (by simpa using hx) (by simpa [Nat.add_assoc] using hy)

/-- Adjoining a right spectator preserves indices of adjacent generators. -/
theorem tensorRightLift_adjacent (R : Matrix (I × I) (I × I) K) (a b i : ℕ) (hi : i + 1 < a) :
    tensorRightLift a b (tensorAdjacent R a i) = tensorAdjacent R (a + b) i := by
  classical
  ext w z
  obtain ⟨⟨u, s⟩, rfl⟩ := (Fin.appendEquiv (α := I) a b).surjective w
  obtain ⟨⟨v, t⟩, rfl⟩ := (Fin.appendEquiv (α := I) a b).surjective z
  change tensorRightLift a b (tensorAdjacent R a i) (Fin.append u s) (Fin.append v t) =
    tensorAdjacent R (a + b) i (Fin.append u s) (Fin.append v t)
  rw [tensorRightLift_apply, tensorAdjacent_apply_of_bound R hi,
    tensorAdjacent_apply_of_bound R (show i + 1 < a + b by omega), Matrix.one_apply]
  simp only [append_agree_left hi]
  change _ = if wordAgreeExceptPair i u v ∧ s = t then
    R ((Fin.append u s) (Fin.castAdd b ⟨i, by omega⟩),
      (Fin.append u s) (Fin.castAdd b ⟨i + 1, hi⟩))
      ((Fin.append v t) (Fin.castAdd b ⟨i, by omega⟩),
      (Fin.append v t) (Fin.castAdd b ⟨i + 1, hi⟩)) else 0
  simp only [Fin.append_left]
  by_cases huv : wordAgreeExceptPair i u v <;> by_cases hst : s = t <;> simp [huv, hst]

/-- Adjoining a left spectator shifts each adjacent index by its degree. -/
theorem tensorLeftLift_adjacent (R : Matrix (I × I) (I × I) K) (a b i : ℕ) (hi : i + 1 < b) :
    tensorLeftLift a b (tensorAdjacent R b i) = tensorAdjacent R (a + b) (a + i) := by
  classical
  ext w z
  obtain ⟨⟨u, s⟩, rfl⟩ := (Fin.appendEquiv (α := I) a b).surjective w
  obtain ⟨⟨v, t⟩, rfl⟩ := (Fin.appendEquiv (α := I) a b).surjective z
  change tensorLeftLift a b (tensorAdjacent R b i) (Fin.append u s) (Fin.append v t) =
    tensorAdjacent R (a + b) (a + i) (Fin.append u s) (Fin.append v t)
  rw [tensorLeftLift_apply, tensorAdjacent_apply_of_bound R hi,
    tensorAdjacent_apply_of_bound R (show a + i + 1 < a + b by omega), Matrix.one_apply]
  simp only [append_agree_right hi]
  have h₀ : (⟨a + i, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨i, by omega⟩ := rfl
  have h₁ : (⟨a + i + 1, by omega⟩ : Fin (a + b)) = Fin.natAdd a ⟨i + 1, hi⟩ := Fin.ext (by simp [Nat.add_assoc])
  rw [h₀, h₁]
  simp only [Fin.append_right]
  by_cases huv : u = v <;> by_cases hst : wordAgreeExceptPair i s t <;> simp [huv, hst]

/-- The projectors in a tensor degree are defined by the adjacent braid in
that same degree. -/
noncomputable def tensorProjector (R : Matrix (I × I) (I × I) K) (q : K) (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) K :=
  Hecke.antisymmetrizer (fun i => (-q) • tensorAdjacent R n i) (q ^ 2) n

theorem tensorRightLift_projector (R : Matrix (I × I) (I × I) K) (q : K) (a b : ℕ) :
    tensorRightLift a b (tensorProjector R q a) =
      Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (a + b) i) (q ^ 2) 0 a := by
  unfold tensorProjector Hecke.blockProjector
  rw [Hecke.antisymmetrizer_map]
  apply Hecke.antisymmetrizer_congr
  intro i hi
  rw [map_smul, tensorRightLift_adjacent R a b i hi, Nat.zero_add]

theorem tensorLeftLift_projector (R : Matrix (I × I) (I × I) K) (q : K) (a b : ℕ) :
    tensorLeftLift a b (tensorProjector R q b) =
      Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (a + b) i) (q ^ 2) a b := by
  unfold tensorProjector Hecke.blockProjector
  rw [Hecke.antisymmetrizer_map]
  apply Hecke.antisymmetrizer_congr
  intro i hi
  rw [map_smul, tensorLeftLift_adjacent R a b i hi]

theorem tensorBothLift_projector (R : Matrix (I × I) (I × I) K) (q : K) (a b c : ℕ) :
    tensorRightLift (a + b) c (tensorLeftLift a b (tensorProjector R q b)) =
      Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (a + b + c) i) (q ^ 2) a b := by
  rw [tensorLeftLift_projector]
  unfold Hecke.blockProjector
  rw [Hecke.antisymmetrizer_map]
  apply Hecke.antisymmetrizer_congr
  intro i hi
  rw [map_smul, tensorRightLift_adjacent R (a + b) c (a + i) (by omega)]

/-- Vanishing in one tensor degree implies vanishing of the same projector
in every contiguous placement with spectator factors. -/
theorem tensorBlockProjector_eq_zero (R : Matrix (I × I) (I × I) K) (q : K)
    (n a b : ℕ) (hab : a + b ≤ n) (hzero : tensorProjector R q b = 0) :
    Hecke.blockProjector (fun i => (-q) • tensorAdjacent R n i) (q ^ 2) a b = 0 := by
  generalize hdiff : n - (a + b) = c
  have he : n = a + b + c := by omega
  subst n
  rw [← tensorBothLift_projector, hzero, map_zero, map_zero]

/-- The two lifts of an identical block multiply to its tensor square
in the block coordinates. -/
theorem tensorLifts_mul_same {n : ℕ} (M : Matrix (Fin n → I) (Fin n → I) K) :
    tensorRightLift n n M * tensorLeftLift n n M =
      Matrix.reindexAlgEquiv K K (Fin.appendEquiv n n) (M ⊗ₖ M) := by
  change Matrix.reindexAlgEquiv K K (Fin.appendEquiv n n) (M ⊗ₖ 1) *
    Matrix.reindexAlgEquiv K K (Fin.appendEquiv n n) (1 ⊗ₖ M) = _
  rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem word_eq_ascending {A : Type*} [Ring A] (t : ℕ → A) (a k : ℕ) :
    Hecke.word t a k = BraidWord.ascending t a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Hecke.word_succ, BraidWord.ascending, ih]

private theorem fusedWord_eq_descending {A : Type*} [Ring A] (t : ℕ → A) (p m : ℕ) :
    Hecke.fusedWord t p m = BraidWord.descending (fun j => BraidWord.ascending t j p) 0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Hecke.fusedWord, BraidWord.descending_split, BraidWord.descending, BraidWord.descending,
      one_mul, Nat.zero_add, ih, word_eq_ascending]

/-- For a normalized adjacent Hecke system, closedness of the elementary
braid and vanishing of the next tensor projector force the top to have
rank one. -/
theorem tensorProjector_rank_one_of_system (R : Matrix (I × I) (I × I) K) (q : K) (hq : q ≠ 0)
    (p : ℕ) (hp : 0 < p)
    (s : Hecke.System K (Matrix (Fin (p + p) → I) (Fin (p + p) → I) K)
      (q ^ 2) (p + p - 1))
    (hT : s.T = fun i => (-q) • tensorAdjacent R (p + p) i)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hn : ∀ k < p + 1, Hecke.geometric (q ^ 2) (k + 1) ≠ 0)
    (hne : tensorProjector R q p ≠ 0)
    (hnext : tensorProjector R q (p + 1) = 0) :
    Module.finrank K (LinearMap.range (tensorProjector R q p).mulVecLin) = 1 := by
  let P := tensorProjector R q p
  let W := wordBlockCrossing R p p
  let e := Matrix.reindexAlgEquiv K K (Fin.appendEquiv (α := I) p p)
  have hPleft : Hecke.blockProjector s.T (q ^ 2) 0 p = tensorRightLift p p P := by
    rw [hT, tensorRightLift_projector]
  have hPright : Hecke.blockProjector s.T (q ^ 2) p p = tensorLeftLift p p P := by
    rw [hT, tensorLeftLift_projector]
  have htop : P * P = P := by
    have h := s.idempotent (n := p) (by omega) (fun k hk => hn k (by omega))
    change Hecke.antisymmetrizer s.T (q ^ 2) p * Hecke.antisymmetrizer s.T (q ^ 2) p = _ at h
    have hUnshift : Hecke.antisymmetrizer s.T (q ^ 2) p = tensorRightLift p p P := by
      rw [← hPleft, Hecke.blockProjector]
      simp only [Nat.zero_add]
    rw [hUnshift, ← map_mul] at h
    have hNonempty : Nonempty (Fin p → I) := by
      by_contra! he
      apply hne
      ext u
      exact (he.false u).elim
    let u := hNonempty.some
    ext x y
    have he := congrArg (fun M : Matrix (Fin (p + p) → I) (Fin (p + p) → I) K =>
      M (Fin.append x u) (Fin.append y u)) h
    simpa only [tensorRightLift_apply, Matrix.one_apply, ite_true, mul_one] using he
  have hW : e W = Hecke.fusedWord (s.originalGenerator q) p p := by
    have hOriginal : s.originalGenerator q = tensorAdjacent R (p + p) := by
      funext i
      change (-q)⁻¹ • s.T i = _
      rw [hT, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul]
    rw [hOriginal, fusedWord_eq_descending, ← wordBlockCrossingMatrix_eq_word]
    unfold wordBlockCrossingMatrix
    rw [blockOutputEquiv_self]
    rfl
  have ha (a : ℕ) (ha' : a < p) : Hecke.blockProjector s.T (q ^ 2) a (p + 1) = 0 := by
    rw [hT]
    exact tensorBlockProjector_eq_zero R q (p + p) a (p + 1) (by omega) hnext
  have h := s.original_fused_top_action q hp (by omega) hn ha
  dsimp only at h
  rw [hPleft, hPright, ← hW, tensorLifts_mul_same] at h
  obtain ⟨h₁, h₂, c, hc⟩ := h
  refine finrank_range_eq_one_of_closed_block_scalar P htop hne W
    (wordBlockCrossing_closed R hclosed p p) ?_ ?_ c ?_
  · apply e.injective
    simpa only [map_mul, ← show e (P ⊗ₖ 1) = tensorRightLift p p P from rfl,
      ← show e (1 ⊗ₖ P) = tensorLeftLift p p P from rfl] using h₁
  · apply e.injective
    simpa only [map_mul, ← show e (P ⊗ₖ 1) = tensorRightLift p p P from rfl,
      ← show e (1 ⊗ₖ P) = tensorLeftLift p p P from rfl] using h₂
  · apply e.injective
    simpa only [map_mul, map_smul] using hc

end QuantumCharacteristicIdentities
