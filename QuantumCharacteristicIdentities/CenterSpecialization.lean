module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Finite-degree specialization for centralizer calculations

A finite collection of commutator equations can be represented by one matrix.
If a set of proposed central elements lies in its kernel and specializes to
a spanning set of the specialized kernel, it spans the generic kernel.
The result applies to coefficient rings with split specialization, including
evaluation of polynomial coefficients.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

/-- Specialization of a matrix cannot increase its rank over a generic fiber. -/
private theorem rank_map_le_of_split_specialization_square
    {C K F m : Type*} [CommRing C] [Field K] [Field F] [Fintype m] [DecidableEq m]
    (generic : C →+* F) (hgeneric : Function.Injective generic)
    (specialize : C →+* K) (lift : K →+* C) (hsplit : Function.RightInverse lift specialize)
    (M : Matrix m m C) : (M.map specialize).rank ≤ (M.map generic).rank := by
  classical
  obtain ⟨V, U, e, -, -, he⟩ := Matrix.exists_rank_normal_form (M.map specialize)
  let f : Fin (M.map specialize).rank → m := e.symm ∘ Sum.inl
  let B : Matrix m m C := V.map lift * M * U.map lift
  have hB : B.map specialize = (Matrix.fromBlocks 1 0 0 0).submatrix e e := by
    have hl (A : Matrix m m K) : (A.map lift).map specialize = A := by
      ext i j
      exact hsplit (A i j)
    simpa only [B, Matrix.map_mul, hl] using he
  have hid : (B.submatrix f f).map specialize = 1 := by
    change (B.map specialize).submatrix f f = _
    rw [hB]
    ext i j
    simp [f, Matrix.one_apply]
  have hd : (B.submatrix f f).det ≠ 0 := by
    intro h
    have : specialize (B.submatrix f f).det = (1 : K) := by
      rw [specialize.map_det]
      change ((B.submatrix f f).map specialize).det = 1
      rw [hid, Matrix.det_one]
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hd' : ((B.map generic).submatrix f f).det ≠ 0 := by
    change (generic.mapMatrix (B.submatrix f f)).det ≠ 0
    rwa [← generic.map_det, map_ne_zero_iff _ hgeneric]
  calc
    (M.map specialize).rank = ((B.map generic).submatrix f f).rank := by
      rw [Matrix.rank_of_det_ne_zero hd', Fintype.card_fin]
    _ ≤ (B.map generic).rank := Matrix.rank_submatrix_le _ _ _
    _ ≤ (M.map generic).rank := by
      calc
        (B.map generic).rank = (((V.map lift).map generic) * (M.map generic) *
            ((U.map lift).map generic)).rank := by simp [B]
        _ ≤ (((V.map lift).map generic) * (M.map generic)).rank :=
          Matrix.rank_mul_le_left _ _
        _ ≤ (M.map generic).rank := Matrix.rank_mul_le_right _ _

private theorem rank_zero_padded_matrix
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n K) :
    (Matrix.fromBlocks (0 : Matrix m m K) M 0 (0 : Matrix n n K)).rank = M.rank := by
  let B := Matrix.fromBlocks (0 : Matrix m m K) M 0 (0 : Matrix n n K)
  have hsub : B.submatrix Sum.inl Sum.inr = M := rfl
  refine le_antisymm ?_ (hsub ▸ Matrix.rank_submatrix_le B Sum.inl Sum.inr)
  let P : Matrix (m ⊕ n) m K := (1 : Matrix (m ⊕ n) (m ⊕ n) K).submatrix id Sum.inl
  let Q : Matrix n (m ⊕ n) K := (1 : Matrix (m ⊕ n) (m ⊕ n) K).submatrix Sum.inr id
  have hPB : P * M = Matrix.of (fun i => match i with
      | Sum.inl i => M i
      | Sum.inr _ => 0) := by
    ext i j
    cases i with
    | inl i =>
      simp [P, Matrix.mul_apply, Matrix.one_apply]
    | inr i =>
      simp [P, Matrix.mul_apply]
  have hB : P * M * Q = B := by
    rw [hPB]
    ext i j
    cases i <;> cases j <;> simp [B, Q, Matrix.mul_apply, Matrix.one_apply]
  calc
    B.rank = (P * M * Q).rank := by rw [hB]
    _ ≤ (P * M).rank := Matrix.rank_mul_le_left _ _
    _ ≤ M.rank := Matrix.rank_mul_le_right _ _

/-- Matrix rank can only drop under specialization to a split coefficient field. -/
theorem rank_map_le_of_split_specialization
    {C K F m n : Type*} [CommRing C] [Field K] [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (generic : C →+* F) (hgeneric : Function.Injective generic)
    (specialize : C →+* K) (lift : K →+* C) (hsplit : Function.RightInverse lift specialize)
    (M : Matrix m n C) : (M.map specialize).rank ≤ (M.map generic).rank := by
  have h := rank_map_le_of_split_specialization_square generic hgeneric specialize lift hsplit
    (Matrix.fromBlocks (0 : Matrix m m C) M 0 (0 : Matrix n n C))
  simpa only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero specialize),
    Matrix.map_zero _ (map_zero generic), rank_zero_padded_matrix] using h

/-- In a fixed finite coordinate presentation, specialization can only increase the
dimension of the common kernel of the relations. -/
theorem finrank_ker_map_le_of_split_specialization
    {C K F m n : Type*} [CommRing C] [Field K] [Field F]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (generic : C →+* F) (hgeneric : Function.Injective generic)
    (specialize : C →+* K) (lift : K →+* C) (hsplit : Function.RightInverse lift specialize)
    (M : Matrix m n C) :
    Module.finrank F (M.map generic).mulVecLin.ker ≤
      Module.finrank K (M.map specialize).mulVecLin.ker := by
  have hr := rank_map_le_of_split_specialization generic hgeneric specialize lift hsplit M
  have hf := (M.map generic).mulVecLin.finrank_range_add_finrank_ker
  have hk := (M.map specialize).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi] at hf hk
  omega

/-- If proposed generators of a finite kernel span the specialized kernel, they span it
over the generic field. The equation `M * G = 0` certifies that their lifts lie in the kernel. -/
theorem range_eq_ker_of_split_specialization
    {C K F m n s : Type*} [CommRing C] [Field K] [Field F]
    [Fintype m] [Fintype n] [Fintype s] [DecidableEq m] [DecidableEq n] [DecidableEq s]
    (generic : C →+* F) (hgeneric : Function.Injective generic)
    (specialize : C →+* K) (lift : K →+* C) (hsplit : Function.RightInverse lift specialize)
    (M : Matrix m n C) (G : Matrix n s C) (hMG : M * G = 0)
    (hspan : (G.map specialize).mulVecLin.range = (M.map specialize).mulVecLin.ker) :
    (G.map generic).mulVecLin.range = (M.map generic).mulVecLin.ker := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.map_mul, hMG,
      Matrix.map_zero _ (map_zero generic), Matrix.mulVecLin_zero]
  · calc
      Module.finrank F (M.map generic).mulVecLin.ker ≤
          Module.finrank K (M.map specialize).mulVecLin.ker :=
        finrank_ker_map_le_of_split_specialization generic hgeneric specialize lift hsplit M
      _ = (G.map specialize).rank := by rw [Matrix.rank, hspan]
      _ ≤ (G.map generic).rank :=
        rank_map_le_of_split_specialization generic hgeneric specialize lift hsplit G
      _ = Module.finrank F (G.map generic).mulVecLin.range := rfl

open scoped LaurentPolynomial

/-- Transfer of spanning from a nonzero value of the deformation parameter to the
rational-function field. Here `M` can represent the rescaled commutator equations in one degree. -/
theorem range_eq_ker_over_laurent_fraction_field
    {K m n s : Type*} [Field K] [Fintype m] [Fintype n] [Fintype s]
    [DecidableEq m] [DecidableEq n] [DecidableEq s] (q₀ : Kˣ)
    (M : Matrix m n K[T;T⁻¹]) (G : Matrix n s K[T;T⁻¹]) (hMG : M * G = 0)
    (hspan : let ev := LaurentPolynomial.eval₂ (RingHom.id K) q₀
      (G.map ev).mulVecLin.range = (M.map ev).mulVecLin.ker) :
    let gen := algebraMap K[T;T⁻¹] (FractionRing K[T;T⁻¹])
    (G.map gen).mulVecLin.range = (M.map gen).mulVecLin.ker :=
  range_eq_ker_of_split_specialization _ (IsFractionRing.injective _ _)
    (LaurentPolynomial.eval₂ (RingHom.id K) q₀) LaurentPolynomial.C
    (LaurentPolynomial.eval₂_C _ _) M G hMG hspan

end QuantumCharacteristicIdentities
