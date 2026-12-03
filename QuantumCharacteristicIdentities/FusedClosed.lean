module

public import QuantumCharacteristicIdentities.EvenRankDimension
public import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Closure of crossings of tensor blocks

For a rectangular crossing of two spaces, the first unbraided partial
transpose exchanges the roles of the first incoming and second outgoing
coordinates. After fusing two crossings on neighboring blocks, the bent
matrix factors as a product of two placed bent matrices.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped Kronecker BigOperators

variable {K A B C : Type*} [Field K]

/-- Mixed-space version of the first unbraided partial transpose. -/
def mixedFirstTranspose (R : Matrix (B × A) (A × B) K) : Matrix (A × B) (A × B) K :=
  fun a b => R (a.2, b.1) (a.1, b.2)

/-- Cross a space with an ordered pair of spaces on its right. -/
def fuseCrossingRight [Fintype A] (R₁ : Matrix (B × A) (A × B) K)
    (R₂ : Matrix (C × A) (A × C) K) : Matrix ((B × C) × A) (A × (B × C)) K :=
  fun u v => ∑ x, R₂ (u.1.2, u.2) (x, v.2.2) * R₁ (u.1.1, x) (v.1, v.2.1)

/-- Cross an ordered pair of spaces with a space on its right. -/
def fuseCrossingLeft [Fintype C] (R₁ : Matrix (C × A) (A × C) K)
    (R₂ : Matrix (C × B) (B × C) K) : Matrix (C × (A × B)) ((A × B) × C) K :=
  fun u v => ∑ x, R₁ (u.1, u.2.1) (v.1.1, x) * R₂ (x, u.2.2) (v.1.2, v.2)

variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [DecidableEq A] in
/-- The two successive crossings on three slots when the left space
crosses the two on its right. -/
theorem fuseCrossingRight_eq_composition (R₁ : Matrix (B × A) (A × B) K)
    (R₂ : Matrix (C × A) (A × C) K) :
    fuseCrossingRight R₁ R₂ =
      Matrix.reindex (Equiv.prodAssoc B C A).symm (Equiv.refl (B × (A × C)))
        ((1 : Matrix B B K) ⊗ₖ R₂) *
      Matrix.reindex (Equiv.prodAssoc B A C) (Equiv.prodAssoc A B C)
        (R₁ ⊗ₖ (1 : Matrix C C K)) := by
  ext ⟨⟨b, c⟩, a⟩ ⟨a', b', c'⟩
  change (∑ x, R₂ (c, a) (x, c') * R₁ (b, x) (a', b')) =
    ∑ t : B × (A × C),
      ((1 : Matrix B B K) b t.1 * R₂ (c, a) t.2) *
        (R₁ (t.1, t.2.1) (a', b') * (1 : Matrix C C K) t.2.2 c')
  simp [Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

omit [DecidableEq C] in
/-- The two successive crossings on three slots when the right space
crosses the two on its left. -/
theorem fuseCrossingLeft_eq_composition (R₁ : Matrix (C × A) (A × C) K)
    (R₂ : Matrix (C × B) (B × C) K) :
    fuseCrossingLeft R₁ R₂ =
      Matrix.reindex (Equiv.prodAssoc C A B) (Equiv.prodAssoc A C B)
        (R₁ ⊗ₖ (1 : Matrix B B K)) *
      Matrix.reindex (Equiv.refl (A × (C × B))) (Equiv.prodAssoc A B C).symm
        ((1 : Matrix A A K) ⊗ₖ R₂) := by
  ext ⟨c, a, b⟩ ⟨⟨a', b'⟩, c'⟩
  change (∑ x, R₁ (c, a) (a', x) * R₂ (x, b) (b', c')) =
    ∑ t : A × (C × B),
      (R₁ (c, a) (t.1, t.2.1) * (1 : Matrix B B K) b t.2.2) *
        ((1 : Matrix A A K) t.1 a' * R₂ t.2 (b', c'))
  simp [Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

private theorem kronecker_isUnit {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {M : Matrix I I K} {N : Matrix J J K}
    (hM : IsUnit M) (hN : IsUnit N) : IsUnit (M ⊗ₖ N) := by
  obtain ⟨M', hM'⟩ := isUnit_iff_exists_inv'.mp hM
  obtain ⟨N', hN'⟩ := isUnit_iff_exists_inv'.mp hN
  exact isUnit_iff_exists_inv'.mpr ⟨M' ⊗ₖ N', by
    rw [← Matrix.mul_kronecker_mul, hM', hN', Matrix.one_kronecker_one]⟩

private def placeFirstTwo (M : Matrix (A × B) (A × B) K) :
    Matrix (A × B × C) (A × B × C) K :=
  fun a b => M (a.1, a.2.1) (b.1, b.2.1) * (1 : Matrix C C K) a.2.2 b.2.2

private def placeFirstLast (M : Matrix (A × C) (A × C) K) :
    Matrix (A × B × C) (A × B × C) K :=
  fun a b => M (a.1, a.2.2) (b.1, b.2.2) * (1 : Matrix B B K) a.2.1 b.2.1

private theorem placeFirstTwo_isUnit {M : Matrix (A × B) (A × B) K} (h : IsUnit M) :
    IsUnit (placeFirstTwo (C := C) M) := by
  exact (kronecker_isUnit h isUnit_one).map
    (Matrix.reindexRingEquiv K (Equiv.prodAssoc A B C))

private theorem placeFirstLast_isUnit {M : Matrix (A × C) (A × C) K} (h : IsUnit M) :
    IsUnit (placeFirstLast (B := B) M) := by
  exact (kronecker_isUnit h isUnit_one).map (Matrix.reindexRingEquiv K
    ((Equiv.prodAssoc A C B).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.prodComm C B))))

omit [DecidableEq A] in
private theorem mixedFirstTranspose_fuseCrossingRight
    (R₁ : Matrix (B × A) (A × B) K) (R₂ : Matrix (C × A) (A × C) K) :
    mixedFirstTranspose (fuseCrossingRight R₁ R₂) =
      placeFirstTwo (C := C) (mixedFirstTranspose R₁) * placeFirstLast (B := B) (mixedFirstTranspose R₂) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [mixedFirstTranspose, fuseCrossingRight, placeFirstTwo, placeFirstLast, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul, mul_comm, eq_comm]

omit [DecidableEq C] in
private theorem mixedFirstTranspose_fuseCrossingLeft
    (R₁ : Matrix (C × A) (A × C) K) (R₂ : Matrix (C × B) (B × C) K) :
    Matrix.reindexRingEquiv K (Equiv.prodAssoc A B C) (mixedFirstTranspose (fuseCrossingLeft R₁ R₂)) =
      placeFirstLast (B := B) (mixedFirstTranspose R₁) *
        ((1 : Matrix A A K) ⊗ₖ mixedFirstTranspose R₂) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  change (∑ x, R₁ (c, a') (a, x) * R₂ (x, b') (b, c')) = _
  simp [mixedFirstTranspose, placeFirstLast, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul, mul_comm, eq_comm]

/-- If each right crossing has an invertible partial transpose, then so
 does crossing the tensor product of the two spaces. -/
theorem fuseCrossingRight_closed (R₁ : Matrix (B × A) (A × B) K)
    (R₂ : Matrix (C × A) (A × C) K) (h₁ : IsUnit (mixedFirstTranspose R₁))
    (h₂ : IsUnit (mixedFirstTranspose R₂)) :
    IsUnit (mixedFirstTranspose (fuseCrossingRight R₁ R₂)) := by
  rw [mixedFirstTranspose_fuseCrossingRight]
  exact (placeFirstTwo_isUnit h₁).mul (placeFirstLast_isUnit h₂)

/-- If each left crossing has an invertible partial transpose, then so
 does crossing the tensor product of the two spaces. -/
theorem fuseCrossingLeft_closed (R₁ : Matrix (C × A) (A × C) K)
    (R₂ : Matrix (C × B) (B × C) K) (h₁ : IsUnit (mixedFirstTranspose R₁))
    (h₂ : IsUnit (mixedFirstTranspose R₂)) :
    IsUnit (mixedFirstTranspose (fuseCrossingLeft R₁ R₂)) := by
  let r := Matrix.reindexRingEquiv K (Equiv.prodAssoc A B C)
  have h : IsUnit (r (mixedFirstTranspose (fuseCrossingLeft R₁ R₂))) := by
    rw [show r _ = _ from mixedFirstTranspose_fuseCrossingLeft R₁ R₂]
    exact (placeFirstLast_isUnit h₁).mul (kronecker_isUnit isUnit_one h₂)
  have h' := h.map r.symm
  rwa [RingEquiv.symm_apply_apply] at h'

section Words

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reindex each incoming factor and its matching outgoing factor. -/
def reindexCrossing {L R L' R' : Type*} (e : L ≃ L') (f : R ≃ R')
    (M : Matrix (R × L) (L × R) K) : Matrix (R' × L') (L' × R') K :=
  Matrix.reindex (Equiv.prodCongr f e) (Equiv.prodCongr e f) M

private theorem reindexCrossing_closed {L R L' R' : Type*} [Fintype L] [Fintype R]
    [Fintype L'] [Fintype R'] [DecidableEq L] [DecidableEq R] [DecidableEq L'] [DecidableEq R']
    (e : L ≃ L') (f : R ≃ R') (M : Matrix (R × L) (L × R) K)
    (h : IsUnit (mixedFirstTranspose M)) : IsUnit (mixedFirstTranspose (reindexCrossing e f M)) := by
  exact h.map (Matrix.reindexRingEquiv K (Equiv.prodCongr e f))

/-- The ordinary interchange of two factors, including an empty tensor factor. -/
def flipCrossing {L R : Type*} [DecidableEq L] [DecidableEq R] :
    Matrix (R × L) (L × R) K :=
  fun u v => if u = v.swap then 1 else 0

private theorem flipCrossing_closed {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] : IsUnit (mixedFirstTranspose (flipCrossing (K := K) (L := L) (R := R))) := by
  have h : mixedFirstTranspose (flipCrossing (K := K) (L := L) (R := R)) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [mixedFirstTranspose, flipCrossing, Matrix.one_apply, Prod.mk.injEq, and_comm,
      show c = a ↔ a = c from eq_comm]
  rw [h]
  exact isUnit_one

/-- Move the letter on the right leftward across a tensor word. -/
noncomputable def wordSingleCrossing (R : Matrix (I × I) (I × I) K) :
    (n : ℕ) → Matrix (I × (Fin n → I)) ((Fin n → I) × I) K
  | 0 => flipCrossing
  | n + 1 => reindexCrossing (Fin.consEquiv (fun _ : Fin (n + 1) => I)) (Equiv.refl I)
      (fuseCrossingLeft R (wordSingleCrossing R n))

/-- The positive block crossing of two ordered tensor words, moving the
right letters leftward one at a time in their original order. -/
noncomputable def wordBlockCrossing (R : Matrix (I × I) (I × I) K) :
    (m n : ℕ) → Matrix ((Fin n → I) × (Fin m → I)) ((Fin m → I) × (Fin n → I)) K
  | _, 0 => flipCrossing
  | m, n + 1 => reindexCrossing (Equiv.refl (Fin m → I)) (Fin.consEquiv (fun _ : Fin (n + 1) => I))
      (fuseCrossingRight (wordSingleCrossing R m) (wordBlockCrossing R m n))

private theorem wordSingleCrossing_closed (R : Matrix (I × I) (I × I) K)
    (hR : IsUnit (Trace.firstTransposeUnbraided R)) (n : ℕ) :
    IsUnit (mixedFirstTranspose (wordSingleCrossing R n)) := by
  induction n with
  | zero => exact flipCrossing_closed
  | succ n ih =>
    exact reindexCrossing_closed _ _ _ (fuseCrossingLeft_closed _ _ hR ih)

/-- Closedness of each elementary crossing implies closedness of the
crossing of finite ordered tensor words. -/
theorem wordBlockCrossing_closed (R : Matrix (I × I) (I × I) K)
    (hR : IsUnit (Trace.firstTransposeUnbraided R)) (m n : ℕ) :
    IsUnit (mixedFirstTranspose (wordBlockCrossing R m n)) := by
  induction n with
  | zero => exact flipCrossing_closed
  | succ n ih =>
    exact reindexCrossing_closed _ _ _ (fuseCrossingRight_closed _ _ (wordSingleCrossing_closed R hR m) ih)

end Words

end QuantumCharacteristicIdentities
