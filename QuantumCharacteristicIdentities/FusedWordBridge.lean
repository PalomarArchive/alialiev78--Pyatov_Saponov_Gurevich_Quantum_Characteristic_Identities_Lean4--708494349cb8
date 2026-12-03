module

public import QuantumCharacteristicIdentities.FusedClosed
public import QuantumCharacteristicIdentities.BraidWord
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Matrix word for a crossing with one free letter

Placing the crossing on the full tensor word identifies moving a single
letter left through the block with the ascending product of adjacent
braid operators.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped Kronecker BigOperators

variable {K I : Type*} [Fintype I] [DecidableEq I]

section CoefficientRing

variable [CommRing K]

/-- Lift an operator to the tail of a nonempty tensor word. -/
def tensorHeadLift (n : ℕ) (M : Matrix (Fin n → I) (Fin n → I) K) :
    Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K :=
  Matrix.reindexRingEquiv K (Fin.consEquiv (fun _ : Fin (n + 1) => I)) ((1 : Matrix I I K) ⊗ₖ M)

@[simp] theorem tensorHeadLift_apply (n : ℕ) (M : Matrix (Fin n → I) (Fin n → I) K)
    (a b : I) (u v : Fin n → I) :
    tensorHeadLift n M (Fin.cons a u) (Fin.cons b v) = (1 : Matrix I I K) a b * M u v := rfl

@[simp] theorem tensorHeadLift_mul (n : ℕ)
    (M N : Matrix (Fin n → I) (Fin n → I) K) :
    tensorHeadLift n (M * N) = tensorHeadLift n M * tensorHeadLift n N := by
  unfold tensorHeadLift
  rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

@[simp] theorem tensorHeadLift_one (n : ℕ) :
    tensorHeadLift (I := I) (K := K) n 1 = 1 := by
  unfold tensorHeadLift
  rw [Matrix.one_kronecker_one, map_one]

/-- Act on the first two tensor positions and keep the remaining letters. -/
def tensorFirstPair (R : Matrix (I × I) (I × I) K) (n : ℕ) :
    Matrix (Fin (n + 2) → I) (Fin (n + 2) → I) K :=
  fun u v => R (u 0, u (Fin.succ 0)) (v 0, v (Fin.succ 0)) *
    (1 : Matrix (Fin n → I) (Fin n → I) K) (Fin.tail (Fin.tail u)) (Fin.tail (Fin.tail v))

/-- Place the matrix braid on adjacent tensor positions, numbering from zero. -/
noncomputable def tensorAdjacent (R : Matrix (I × I) (I × I) K) :
    (n i : ℕ) → Matrix (Fin n → I) (Fin n → I) K
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, 0 => tensorFirstPair R n
  | n + 2, i + 1 => tensorHeadLift (n + 1) (tensorAdjacent R (n + 1) i)

end CoefficientRing

variable [Field K]

/-- Equality of all letters outside the positions numbered `i` and `i+1`. -/
def wordAgreeExceptPair {n : ℕ} (i : ℕ) (u v : Fin n → I) : Prop :=
  ∀ j : Fin n, j.val ≠ i → j.val ≠ i + 1 → u j = v j

instance {n : ℕ} (i : ℕ) (u v : Fin n → I) : Decidable (wordAgreeExceptPair i u v) := by
  unfold wordAgreeExceptPair
  infer_instance

omit [Fintype I] [DecidableEq I] in
private theorem wordAgreeExceptPair_cons {n i : ℕ} (a b : I) (u v : Fin n → I) :
    wordAgreeExceptPair (i + 1) (Fin.cons a u) (Fin.cons b v) ↔ a = b ∧ wordAgreeExceptPair i u v := by
  constructor
  · intro h
    refine ⟨h 0 (by simp) (by simp), ?_⟩
    intro j hj hj'
    exact h j.succ (by simpa using hj) (by simpa using hj')
  · rintro ⟨hab, huv⟩ j
    refine Fin.cases (fun _ _ => hab) (fun j hj hj' => ?_) j
    exact huv j (by simpa using hj) (by simpa using hj')

omit [Fintype I] [DecidableEq I] in
private theorem wordAgreeExceptPair_cons_cons {n : ℕ} (a b c d : I) (u v : Fin n → I) :
    wordAgreeExceptPair 0 (Fin.cons a (Fin.cons b u)) (Fin.cons c (Fin.cons d v)) ↔ u = v := by
  constructor
  · intro h
    funext j
    exact h j.succ.succ (by simp) (by simp)
  · intro h j
    subst v
    refine Fin.cases (fun h _ => (h rfl).elim) (fun j => ?_) j
    refine Fin.cases (fun _ h => (h rfl).elim) (fun j _ _ => rfl) j

/-- Entries of an adjacent braid are its two-letter entries when all
other tensor coordinates coincide. -/
theorem tensorAdjacent_apply_of_bound (R : Matrix (I × I) (I × I) K)
    {n i : ℕ} (hi : i + 1 < n) (u v : Fin n → I) :
    tensorAdjacent R n i u v =
      if wordAgreeExceptPair i u v then
        R (u ⟨i, by omega⟩, u ⟨i + 1, hi⟩) (v ⟨i, by omega⟩, v ⟨i + 1, hi⟩)
      else 0 := by
  classical
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨⟨a, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 2) => I)).surjective u
      obtain ⟨⟨b, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 2) => I)).surjective v
      cases i with
      | zero =>
        obtain ⟨⟨c, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective u
        obtain ⟨⟨d, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective v
        change R (a, c) (b, d) * (1 : Matrix _ _ K) u v =
          if wordAgreeExceptPair 0 (Fin.cons a (Fin.cons c u)) (Fin.cons b (Fin.cons d v)) then
            R (a, c) (b, d) else 0
        simp only [wordAgreeExceptPair_cons_cons, Matrix.one_apply, mul_ite, mul_one, mul_zero]
      | succ i =>
        change tensorHeadLift (n + 1) (tensorAdjacent R (n + 1) i) (Fin.cons a u) (Fin.cons b v) =
          if wordAgreeExceptPair (i + 1) (Fin.cons a u) (Fin.cons b v) then
            R (u ⟨i, by omega⟩, u ⟨i + 1, by omega⟩) (v ⟨i, by omega⟩, v ⟨i + 1, by omega⟩) else 0
        rw [tensorHeadLift_apply, ih (by omega)]
        simp only [Matrix.one_apply, wordAgreeExceptPair_cons]
        by_cases hab : a = b <;> simp [hab]

/-- Identify the input and output of the one-letter crossing as words of
length `n+1`. -/
noncomputable def wordSingleCrossingMatrix (R : Matrix (I × I) (I × I) K) (n : ℕ) :
    Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K :=
  Matrix.reindex (Fin.consEquiv (fun _ : Fin (n + 1) => I))
    ((Equiv.prodComm (Fin n → I) I).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => I)))
    (wordSingleCrossing R n)

@[simp] theorem wordSingleCrossingMatrix_apply (R : Matrix (I × I) (I × I) K)
    (a b : I) {n : ℕ} (u v : Fin n → I) :
    wordSingleCrossingMatrix R n (Fin.cons a u) (Fin.snoc v b) =
      wordSingleCrossing R n (a, u) (v, b) := by
  simp [wordSingleCrossingMatrix, Matrix.reindex_apply, Fin.consEquiv_symm_apply,
    Fin.snocEquiv_symm_apply]

private def consTwoEquiv (n : ℕ) : (I × I × (Fin n → I)) ≃ (Fin (n + 2) → I) :=
  (Equiv.prodCongr (Equiv.refl I) (Fin.consEquiv (fun _ : Fin (n + 1) => I))).trans
    (Fin.consEquiv (fun _ : Fin (n + 2) => I))

omit [Fintype I] [DecidableEq I] in
@[simp] private theorem consTwoEquiv_apply (n : ℕ) (a b : I) (w : Fin n → I) :
    consTwoEquiv n (a, b, w) = Fin.cons a (Fin.cons b w) := rfl

private theorem wordSingleCrossingMatrix_succ (R : Matrix (I × I) (I × I) K) (n : ℕ) :
    wordSingleCrossingMatrix R (n + 1) =
      tensorFirstPair R n * tensorHeadLift (n + 1) (wordSingleCrossingMatrix R n) := by
  ext u v
  obtain ⟨⟨a, b, w⟩, rfl⟩ := (consTwoEquiv (I := I) n).surjective u
  obtain ⟨⟨c, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 2) => I)).surjective v
  obtain ⟨⟨d, t⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n + 1) => I)).surjective v
  change wordSingleCrossingMatrix R (n + 1) (Fin.cons a (Fin.cons b w)) (Fin.cons c (Fin.snoc t d)) =
    (tensorFirstPair R n * tensorHeadLift (n + 1) (wordSingleCrossingMatrix R n))
      (Fin.cons a (Fin.cons b w)) (Fin.cons c (Fin.snoc t d))
  rw [Fin.cons_snoc_eq_snoc_cons, wordSingleCrossingMatrix_apply]
  change (∑ x, R (a, b) (c, x) * wordSingleCrossing R n (x, w) (t, d)) = _
  rw [Matrix.mul_apply, ← Equiv.sum_comp (consTwoEquiv (I := I) n), Fintype.sum_prod_type]
  simp only [← Fin.cons_snoc_eq_snoc_cons]
  simp [tensorFirstPair, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

private theorem wordSingleCrossingMatrix_zero (R : Matrix (I × I) (I × I) K) :
    wordSingleCrossingMatrix R 0 = 1 := by
  ext u v
  obtain ⟨⟨a, w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin 1 => I)).surjective u
  obtain ⟨⟨b, t⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin 1 => I)).surjective v
  change wordSingleCrossingMatrix R 0 (Fin.cons a w) (Fin.snoc t b) =
    (1 : Matrix (Fin 1 → I) (Fin 1 → I) K) (Fin.cons a w) (Fin.snoc t b)
  rw [wordSingleCrossingMatrix_apply, wordSingleCrossing]
  have ht : t = w := Subsingleton.elim _ _
  subst t
  have he : (Fin.snoc w b : Fin 1 → I) = Fin.cons b w := by
    funext i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      simp
    subst i
    rfl
  rw [he]
  simp [flipCrossing, Matrix.one_apply, Prod.mk.injEq, Fin.cons_inj]

theorem tensorHeadLift_tensorAdjacent (R : Matrix (I × I) (I × I) K) (n i : ℕ) :
    tensorHeadLift n (tensorAdjacent R n i) = tensorAdjacent R (n + 1) (i + 1) := by
  cases n with
  | zero => simp [tensorAdjacent]
  | succ n => rfl

private theorem ascending_tensorHeadLift (R : Matrix (I × I) (I × I) K) (n k a : ℕ) :
    tensorHeadLift n (BraidWord.ascending (tensorAdjacent R n) a k) =
      BraidWord.ascending (tensorAdjacent R (n + 1)) (a + 1) k := by
  induction k generalizing a with
  | zero => simp [BraidWord.ascending]
  | succ k ih =>
    rw [BraidWord.ascending, BraidWord.ascending, tensorHeadLift_mul, ih, tensorHeadLift_tensorAdjacent]

/-- The normalized matrix word for one column of the block crossing has
exactly the ascending sequence of neighboring generators. -/
theorem wordSingleCrossingMatrix_eq_ascending (R : Matrix (I × I) (I × I) K) (n : ℕ) :
    wordSingleCrossingMatrix R n = BraidWord.ascending (tensorAdjacent R (n + 1)) 0 n := by
  induction n with
  | zero => exact wordSingleCrossingMatrix_zero R
  | succ n ih =>
    rw [wordSingleCrossingMatrix_succ, ih, ascending_tensorHeadLift, BraidWord.ascending]
    rfl

/-- Concatenate the output block followed by the moving block, using the
same total-degree index as the input. -/
def blockOutputEquiv : (p n : ℕ) → ((Fin n → I) × (Fin p → I)) ≃ (Fin (p + n) → I)
  | _, 0 =>
    { toFun := Prod.snd
      invFun := fun w => (Fin.elim0, w)
      left_inv := fun ⟨u, _w⟩ => Prod.ext (Subsingleton.elim _ u) rfl
      right_inv := fun _ => rfl }
  | p, n + 1 =>
    (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.prodCongr (Equiv.refl I) (blockOutputEquiv p n)).trans
          (Fin.consEquiv (fun _ : Fin (p + n + 1) => I))))

omit [Fintype I] [DecidableEq I] in
@[simp] theorem blockOutputEquiv_cons (p n : ℕ) (b : I) (v : Fin n → I) (u : Fin p → I) :
    blockOutputEquiv p (n + 1) (Fin.cons b v, u) = Fin.cons b (blockOutputEquiv p n (v, u)) := rfl

/-- Realize the block crossing as an endomorphism matrix of words of
length `p+n`. -/
noncomputable def wordBlockCrossingMatrix (R : Matrix (I × I) (I × I) K) (p n : ℕ) :
    Matrix (Fin (p + n) → I) (Fin (p + n) → I) K :=
  Matrix.reindex (blockOutputEquiv p n) (Fin.appendEquiv p n) (wordBlockCrossing R p n)

@[simp] theorem wordBlockCrossingMatrix_apply (R : Matrix (I × I) (I × I) K)
    (p n : ℕ) (u v : Fin p → I) (s t : Fin n → I) :
    wordBlockCrossingMatrix R p n (blockOutputEquiv p n (s, u)) (Fin.append v t) =
      wordBlockCrossing R p n (s, u) (v, t) := by
  change wordBlockCrossingMatrix R p n (blockOutputEquiv p n (s, u))
    ((Fin.appendEquiv p n) (v, t)) = _
  simp [wordBlockCrossingMatrix, Matrix.reindex_apply]

/-- The output flattening when the first column has been moved. -/
def firstColumnOutputEquiv (p n : ℕ) :
    ((Fin (p + 1) → I) × (Fin n → I)) ≃ (Fin (p + n + 1) → I) :=
  (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (p + 1) => I)).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl I) (Fin.appendEquiv p n)).trans
        (Fin.consEquiv (fun _ : Fin (p + n + 1) => I))))

/-- The input flattening before the first column has been moved. -/
def firstColumnInputEquiv (p n : ℕ) :
    ((Fin (p + 1) → I) × (Fin n → I)) ≃ (Fin (p + n + 1) → I) :=
  (Equiv.prodCongr
    ((Equiv.prodComm (Fin p → I) I).trans (Fin.snocEquiv (fun _ : Fin (p + 1) => I))).symm
    (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv (fun _ : Fin (n + 1) => I))).trans
        (Fin.appendEquiv p (n + 1))))

omit [Fintype I] [DecidableEq I] in
theorem firstColumnInputEquiv_snoc (p n : ℕ) (v : Fin p → I) (b : I) (t : Fin n → I) :
    firstColumnInputEquiv p n (Fin.snoc v b, t) =
      Fin.append (m := p) (n := n + 1) v (Fin.cons b t) := by
  simp [firstColumnInputEquiv, Fin.snocEquiv_symm_apply]
  rfl

/-- Transport a tensor word along an equality of its length. -/
def wordLengthEquiv {m n : ℕ} (h : m = n) : (Fin m → I) ≃ (Fin n → I) :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl I)

omit [Fintype I] [DecidableEq I] in
private theorem blockOutputEquiv_eq (p n : ℕ) :
    blockOutputEquiv (I := I) p n =
      (Fin.appendEquiv n p).trans (wordLengthEquiv (Nat.add_comm n p)) := by
  induction n with
  | zero =>
    apply Equiv.ext
    rintro ⟨u, v⟩
    change v = Fin.append u v ∘ _
    rw [Fin.append_left_nil u v rfl]
    rfl
  | succ n ih =>
    apply Equiv.ext
    rintro ⟨u, v⟩
    obtain ⟨⟨b, w⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective u
    change blockOutputEquiv p (n + 1) (Fin.cons b w, v) = Fin.append (Fin.cons b w) v ∘ _
    rw [blockOutputEquiv_cons, ih, Fin.append_cons]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- For two blocks of the same length, the matrix uses the same input and
output coordinate equivalence. -/
theorem blockOutputEquiv_self (p : ℕ) : blockOutputEquiv (I := I) p p = Fin.appendEquiv p p := by
  rw [blockOutputEquiv_eq]
  rfl

/-- Recover the two-block indexing from the full tensor-word matrix. -/
theorem wordBlockCrossingMatrix_toBlocks (R : Matrix (I × I) (I × I) K) (p : ℕ) :
    Matrix.reindexRingEquiv K (Fin.appendEquiv (α := I) p p).symm (wordBlockCrossingMatrix R p p) =
      wordBlockCrossing R p p := by
  rw [wordBlockCrossingMatrix, blockOutputEquiv_self]
  exact (Matrix.reindexRingEquiv K (Fin.appendEquiv (α := I) p p)).symm_apply_apply _

omit [Fintype I] [DecidableEq I] in
private theorem firstColumnOutputEquiv_eq (p n : ℕ) :
    firstColumnOutputEquiv (I := I) p n =
      (Fin.appendEquiv (p + 1) n).trans (wordLengthEquiv (Nat.succ_add_eq_add_succ p n)) := by
  apply Equiv.ext
  rintro ⟨w, s⟩
  obtain ⟨⟨a, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (p + 1) => I)).surjective w
  change Fin.cons a (Fin.append u s) = Fin.append (Fin.cons a u) s ∘ _
  rw [Fin.append_cons]
  rfl

omit [Fintype I] [DecidableEq I] in
private theorem firstColumnInputEquiv_eq (p n : ℕ) :
    firstColumnInputEquiv (I := I) p n =
      (Fin.appendEquiv (p + 1) n).trans (wordLengthEquiv (Nat.succ_add_eq_add_succ p n)) := by
  apply Equiv.ext
  rintro ⟨w, s⟩
  obtain ⟨⟨b, v⟩, rfl⟩ := (Fin.snocEquiv (fun _ : Fin (p + 1) => I)).surjective w
  change firstColumnInputEquiv p n (Fin.snoc v b, s) = Fin.append (Fin.snoc v b) s ∘ _
  rw [firstColumnInputEquiv_snoc, Fin.append_right_cons]
  rfl

/-- Lift the first column of the crossing, leaving the later columns fixed. -/
def firstColumnLift (p n : ℕ) (M : Matrix (Fin (p + 1) → I) (Fin (p + 1) → I) K) :
    Matrix (Fin (p + n + 1) → I) (Fin (p + n + 1) → I) K :=
  Matrix.reindex (firstColumnOutputEquiv p n) (firstColumnInputEquiv p n)
    (M ⊗ₖ (1 : Matrix (Fin n → I) (Fin n → I) K))

omit [Fintype I] in
@[simp] theorem firstColumnLift_apply (p n : ℕ)
    (M : Matrix (Fin (p + 1) → I) (Fin (p + 1) → I) K)
    (a b : I) (u v : Fin p → I) (s t : Fin n → I) :
    firstColumnLift p n M (Fin.cons a (Fin.append u s)) (Fin.append (m := p) (n := n + 1) v (Fin.cons b t)) =
      M (Fin.cons a u) (Fin.snoc v b) * (1 : Matrix (Fin n → I) (Fin n → I) K) s t := by
  have hOut : firstColumnOutputEquiv p n (Fin.cons a u, s) = Fin.cons a (Fin.append u s) := rfl
  have hIn := firstColumnInputEquiv_snoc p n v b t
  rw [← hOut, ← hIn]
  simp [firstColumnLift, Matrix.reindex_apply]

@[simp] theorem firstColumnLift_mul (p n : ℕ)
    (M N : Matrix (Fin (p + 1) → I) (Fin (p + 1) → I) K) :
    firstColumnLift p n (M * N) = firstColumnLift p n M * firstColumnLift p n N := by
  have he := (firstColumnInputEquiv_eq (I := I) p n).trans (firstColumnOutputEquiv_eq p n).symm
  unfold firstColumnLift
  simp only [he]
  change Matrix.reindexRingEquiv K (firstColumnOutputEquiv p n) _ =
    Matrix.reindexRingEquiv K (firstColumnOutputEquiv p n) _ * Matrix.reindexRingEquiv K (firstColumnOutputEquiv p n) _
  rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

@[simp] theorem firstColumnLift_one (p n : ℕ) :
    firstColumnLift (I := I) (K := K) p n 1 = 1 := by
  have he := (firstColumnInputEquiv_eq (I := I) p n).trans (firstColumnOutputEquiv_eq p n).symm
  unfold firstColumnLift
  simp only [he, Matrix.one_kronecker_one]
  exact map_one (Matrix.reindexRingEquiv K (firstColumnOutputEquiv p n))

/-- Placing a neighboring generator before a fixed suffix preserves exactly
its position and inserts identity operators on the suffix. -/
theorem firstColumnLift_tensorAdjacent (R : Matrix (I × I) (I × I) K)
    {p n i : ℕ} (hi : i < p) :
    firstColumnLift p n (tensorAdjacent R (p + 1) i) = tensorAdjacent R (p + n + 1) i := by
  let hlen : (p + 1) + n = p + n + 1 := Nat.succ_add_eq_add_succ p n
  let e : ((Fin (p + 1) → I) × (Fin n → I)) ≃ (Fin (p + n + 1) → I) :=
    (Fin.appendEquiv (p + 1) n).trans (wordLengthEquiv hlen)
  have eLeft (u : Fin (p + 1) → I) (s : Fin n → I) (j : Fin (p + 1)) :
      e (u, s) (Fin.cast hlen (j.castAdd n)) = u j := by
    change Fin.append u s (Fin.cast hlen.symm (Fin.cast hlen (j.castAdd n))) = u j
    simp
  have eRight (u : Fin (p + 1) → I) (s : Fin n → I) (j : Fin n) :
      e (u, s) (Fin.cast hlen (j.natAdd (p + 1))) = s j := by
    change Fin.append u s (Fin.cast hlen.symm (Fin.cast hlen (j.natAdd (p + 1)))) = s j
    simp
  ext x y
  obtain ⟨⟨u, s⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨v, t⟩, rfl⟩ := e.surjective y
  have he : wordAgreeExceptPair i (e (u, s)) (e (v, t)) ↔ wordAgreeExceptPair i u v ∧ s = t := by
    constructor
    · intro h
      constructor
      · intro j hj hj'
        simpa only [eLeft, Fin.val_cast, Fin.val_castAdd] using
          h (Fin.cast hlen (j.castAdd n)) hj hj'
      · funext j
        have hj : (Fin.cast hlen (j.natAdd (p + 1))).val ≠ i := by simp; omega
        have hj' : (Fin.cast hlen (j.natAdd (p + 1))).val ≠ i + 1 := by simp; omega
        simpa only [eRight] using h _ hj hj'
    · rintro ⟨h, rfl⟩ j
      let j' := Fin.cast hlen.symm j
      have hj : Fin.cast hlen j' = j := by simp [j']
      rw [← hj]
      refine Fin.addCases (motive := fun r : Fin ((p + 1) + n) =>
        (Fin.cast hlen r).val ≠ i → (Fin.cast hlen r).val ≠ i + 1 →
          e (u, s) (Fin.cast hlen r) = e (v, s) (Fin.cast hlen r)) ?_ ?_ j'
      · intro k hk hk'
        rw [eLeft, eLeft]
        exact h k hk hk'
      · intro k _ _
        rw [eRight, eRight]
  have hLift (M : Matrix (Fin (p + 1) → I) (Fin (p + 1) → I) K) :
      firstColumnLift p n M (e (u, s)) (e (v, t)) =
        M u v * (1 : Matrix (Fin n → I) (Fin n → I) K) s t := by
    unfold firstColumnLift
    rw [firstColumnOutputEquiv_eq, firstColumnInputEquiv_eq]
    change Matrix.reindex e e _ (e (u, s)) (e (v, t)) = _
    simp [Matrix.reindex_apply]
  have hidx₂ : i + 1 < p + n + 1 := by omega
  have hx0 : e (u, s) ⟨i, by omega⟩ = u ⟨i, by omega⟩ :=
    eLeft u s ⟨i, by omega⟩
  have hx1 : e (u, s) ⟨i + 1, hidx₂⟩ = u ⟨i + 1, by omega⟩ :=
    eLeft u s ⟨i + 1, by omega⟩
  have hy0 : e (v, t) ⟨i, by omega⟩ = v ⟨i, by omega⟩ :=
    eLeft v t ⟨i, by omega⟩
  have hy1 : e (v, t) ⟨i + 1, hidx₂⟩ = v ⟨i + 1, by omega⟩ :=
    eLeft v t ⟨i + 1, by omega⟩
  rw [hLift, tensorAdjacent_apply_of_bound R (show i + 1 < p + 1 by omega),
    tensorAdjacent_apply_of_bound R hidx₂, hx0, hx1, hy0, hy1, Matrix.one_apply]
  simp only [he]
  by_cases h : s = t <;> simp [h]

/-- The crossing of a new column is an ascending word followed by the
remaining block crossing on the tail. -/
theorem wordBlockCrossingMatrix_step (R : Matrix (I × I) (I × I) K) (p n : ℕ) :
    wordBlockCrossingMatrix R p (n + 1) =
      tensorHeadLift (p + n) (wordBlockCrossingMatrix R p n) *
        firstColumnLift p n (BraidWord.ascending (tensorAdjacent R (p + 1)) 0 p) := by
  rw [← wordSingleCrossingMatrix_eq_ascending]
  ext u v
  obtain ⟨⟨s, u⟩, rfl⟩ := (blockOutputEquiv (I := I) p (n + 1)).surjective u
  obtain ⟨⟨v, t⟩, rfl⟩ := (Fin.appendEquiv (α := I) p (n + 1)).surjective v
  obtain ⟨⟨a, s⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective s
  obtain ⟨⟨b, t⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => I)).surjective t
  change wordBlockCrossingMatrix R p (n + 1) (blockOutputEquiv p (n + 1) (Fin.cons a s, u))
    (Fin.append v (Fin.cons b t)) = _
  rw [wordBlockCrossingMatrix_apply]
  change (∑ x, wordBlockCrossing R p n (s, u) (x, t) * wordSingleCrossing R p (a, x) (v, b)) = _
  change _ = (tensorHeadLift (p + n) (wordBlockCrossingMatrix R p n) *
    firstColumnLift p n (wordSingleCrossingMatrix R p))
    (Fin.cons a (blockOutputEquiv p n (s, u))) (Fin.append (m := p) (n := n + 1) v (Fin.cons b t))
  let e : (I × ((Fin p → I) × (Fin n → I))) ≃ (Fin (p + n + 1) → I) :=
    (Equiv.prodCongr (Equiv.refl I) (Fin.appendEquiv p n)).trans
      (Fin.consEquiv (fun _ : Fin (p + n + 1) => I))
  have he (z : I × ((Fin p → I) × (Fin n → I))) : e z = Fin.cons z.1 (Fin.append z.2.1 z.2.2) := rfl
  rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [he, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

private theorem wordBlockCrossingMatrix_zero (R : Matrix (I × I) (I × I) K) (p : ℕ) :
    wordBlockCrossingMatrix R p 0 = 1 := by
  ext u v
  have h := wordBlockCrossingMatrix_apply R p 0 u v Fin.elim0 Fin.elim0
  change wordBlockCrossingMatrix R p 0 u (Fin.append v (Fin.elim0 : Fin 0 → I)) = _ at h
  rw [Fin.append_right_nil _ _ rfl] at h
  simpa [wordBlockCrossing, flipCrossing, Matrix.one_apply, Prod.mk.injEq] using h

private theorem ascending_firstColumnLift (R : Matrix (I × I) (I × I) K) (p n : ℕ)
    {a k : ℕ} (h : a + k ≤ p) :
    firstColumnLift p n (BraidWord.ascending (tensorAdjacent R (p + 1)) a k) =
      BraidWord.ascending (tensorAdjacent R (p + n + 1)) a k := by
  induction k generalizing a with
  | zero => simp [BraidWord.ascending]
  | succ k ih =>
    rw [BraidWord.ascending, BraidWord.ascending, firstColumnLift_mul,
      firstColumnLift_tensorAdjacent R (by omega), ih (by omega)]

private theorem descending_tensorHeadLift (R : Matrix (I × I) (I × I) K) (n p k a : ℕ) :
    tensorHeadLift n (BraidWord.descending (fun j => BraidWord.ascending (tensorAdjacent R n) j p) a k) =
      BraidWord.descending (fun j => BraidWord.ascending (tensorAdjacent R (n + 1)) j p) (a + 1) k := by
  induction k generalizing a with
  | zero => simp [BraidWord.descending]
  | succ k ih =>
    simp only [BraidWord.descending, tensorHeadLift_mul, ih, ascending_tensorHeadLift]

/-- On finite words the block braid is the descending product of its
ascending column words. -/
theorem wordBlockCrossingMatrix_eq_word (R : Matrix (I × I) (I × I) K) (p n : ℕ) :
    wordBlockCrossingMatrix R p n =
      BraidWord.descending (fun j => BraidWord.ascending (tensorAdjacent R (p + n)) j p) 0 n := by
  induction n with
  | zero => exact wordBlockCrossingMatrix_zero R p
  | succ n ih =>
    rw [wordBlockCrossingMatrix_step, ih, descending_tensorHeadLift,
      ascending_firstColumnLift R p n (by omega), BraidWord.descending]
    rfl

end QuantumCharacteristicIdentities
