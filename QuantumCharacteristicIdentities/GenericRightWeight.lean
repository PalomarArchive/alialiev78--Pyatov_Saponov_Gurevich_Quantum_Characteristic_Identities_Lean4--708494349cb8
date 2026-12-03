module

public import QuantumCharacteristicIdentities.CanonicalTensorSystem
public import QuantumCharacteristicIdentities.EvenRankClosed

/-!
# The right quantum trace weight of an even closed braiding

The boundary compression of the canonical top antisymmetrizer gives the
right quantum trace weight as a contraction of the top tensors, with the
normalization of (2.23) in Gurevich–Pyatov–Saponov.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped BigOperators

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Coordinates for a word with its final letter separated. -/
def rightTopEquiv (n : ℕ) : ((Fin n → I) × I) ≃ (Fin (n + 1) → I) :=
  (Equiv.prodComm (Fin n → I) I).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => I))

/-- Coordinates for a word with its final two letters separated. -/
def rightTripleEquiv (n : ℕ) : (((Fin n → I) × I) × I) ≃ (Fin (n + 2) → I) :=
  (Equiv.prodAssoc (Fin n → I) I I).trans
    (((Equiv.refl (Fin n → I)).prodCongr (finTwoArrowEquiv I).symm).trans
      (Fin.appendEquiv n 2))

omit [Fintype I] [DecidableEq I] in
private theorem rightTripleEquiv_apply (n : ℕ) (w : Fin n → I) (a b : I) :
    rightTripleEquiv n ((w, a), b) = Fin.snoc (Fin.snoc w a) b := by
  change Fin.append w ((finTwoArrowEquiv I).symm (a, b)) = _
  have h : (finTwoArrowEquiv I).symm (a, b) = Fin.snoc (fun _ : Fin 1 => a) b := by
    funext i
    have h₀ : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h₁ : (1 : Fin 2) = Fin.last 1 := rfl
    fin_cases i
    · change a = (Fin.snoc (fun _ : Fin 1 => a) b : Fin 2 → I) 0
      rw [h₀, Fin.snoc_castSucc]
    · change b = (Fin.snoc (fun _ : Fin 1 => a) b : Fin 2 → I) 1
      rw [h₁, Fin.snoc_last]
  rw [h, Fin.append_snoc, Fin.append_right_eq_snoc]

/-- In final-letter coordinates, the last adjacent operator is the braid
on the final two tensor factors. -/
theorem tensorAdjacent_last_rightTriple (R : Matrix (I × I) (I × I) K) (n : ℕ) :
    Matrix.reindex (rightTripleEquiv (I := I) n).symm (rightTripleEquiv (I := I) n).symm
      (tensorAdjacent R (n + 2) n) = Hecke.lastLegBraid R := by
  have h : tensorLeftLift n 2 (tensorAdjacent R 2 0) = tensorAdjacent R (n + 2) n := by
    simpa using tensorLeftLift_adjacent R n 2 0 (by decide)
  rw [← h]
  ext ⟨⟨u, a⟩, b⟩ ⟨⟨v, c⟩, d⟩
  change tensorLeftLift n 2 (tensorAdjacent R 2 0)
    (Fin.append u ((finTwoArrowEquiv I).symm (a, b)))
    (Fin.append v ((finTwoArrowEquiv I).symm (c, d))) = _
  rw [tensorLeftLift_apply, tensorAdjacent_two]
  simp [Matrix.one_apply, Hecke.lastLegBraid, Matrix.coe_reindexAlgEquiv, ite_mul]

/-- In final-letter coordinates, the unshifted top projector leaves the
last tensor factor untouched. -/
theorem unshiftedTensorProjector_rightTriple (R : Matrix (I × I) (I × I) K) (q : K) (n : ℕ) :
    Matrix.reindex (rightTripleEquiv (I := I) n).symm (rightTripleEquiv (I := I) n).symm
      (Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (n + 2) i) (q ^ 2) 0 (n + 1)) =
    Trace.liftFirst (J := I) (Matrix.reindex (rightTopEquiv (I := I) n).symm
      (rightTopEquiv (I := I) n).symm (tensorProjector R q (n + 1))) := by
  rw [← tensorRightLift_projector R q (n + 1) 1]
  ext ⟨⟨u, a⟩, b⟩ ⟨⟨v, c⟩, d⟩
  change tensorRightLift (n + 1) 1 (tensorProjector R q (n + 1))
      (rightTripleEquiv n ((u, a), b)) (rightTripleEquiv n ((v, c), d)) =
    if b = d then tensorProjector R q (n + 1) (Fin.snoc u a) (Fin.snoc v c) else 0
  rw [rightTripleEquiv_apply, rightTripleEquiv_apply]
  have hs (w : Fin (n + 1) → I) (x : I) : Fin.append w (fun _ : Fin 1 => x) = Fin.snoc w x :=
    Fin.append_right_eq_snoc _ _
  rw [← hs, ← hs, tensorRightLift_apply]
  have hconst : (fun _ : Fin 1 => b) = (fun _ : Fin 1 => d) ↔ b = d :=
    ⟨fun h => congrFun h 0, fun h => congrArg (fun x _ => x) h⟩
  simp only [Matrix.one_apply, hconst, mul_ite, mul_one, mul_zero]

/-- Contract the top projector over all indices except the final leg. -/
def rightTensorWeight (n : ℕ) (P : Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K) :
    Matrix I I K :=
  fun a b => ∑ w : Fin n → I, P (Fin.snoc w a) (Fin.snoc w b)

omit [DecidableEq I] in
/-- Express the right contraction as the contraction of the top tensors. -/
theorem rightTensorWeight_factorization (n : ℕ)
    (u v : (Fin (n + 1) → I) → K) :
    rightTensorWeight n (vecMulVec u v) =
      Trace.rightTopWeight (u ∘ rightTopEquiv n) (v ∘ rightTopEquiv n) := rfl

omit [DecidableEq I] in
/-- Taking the ordinary trace of the right contraction traces all tensor legs. -/
theorem trace_rightTensorWeight (n : ℕ) (P : Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K) :
    Matrix.trace (rightTensorWeight n P) = Matrix.trace P := by
  let e := rightTopEquiv (I := I) n
  let f (x : (Fin n → I) × I) := P (e x) (e x)
  calc
    _ = ∑ a : I, ∑ w : Fin n → I, f (w, a) := rfl
    _ = ∑ w : Fin n → I, ∑ a : I, f (w, a) := Finset.sum_comm
    _ = ∑ x, f x := (Fintype.sum_prod_type f).symm
    _ = _ := e.sum_comp (fun w => P w w)

/-- The right weight in (2.23) depends only on the canonical top
antisymmetrizer. The inverse of the partial transpose and the usual
top nonzero and next zero conditions suffice. -/
theorem rightWeightOfInverse_eq_rightTensorWeight
    (R inv : Matrix (I × I) (I × I) K) (q : K) (hq : q ≠ 0) (n : ℕ)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hinv : Trace.firstTransposeUnbraided R * inv = 1)
    (hn : ∀ j < n + 2, Hecke.geometric (q ^ 2) (j + 1) ≠ 0)
    (hne : tensorProjector R q (n + 1) ≠ 0)
    (hnext : tensorProjector R q (n + 2) = 0) :
    Trace.rightWeightOfInverse inv =
      (qInteger q (n + 1) / q ^ (n + 1)) • rightTensorWeight n (tensorProjector R q (n + 1)) := by
  let e := rightTopEquiv (I := I) n
  let P := tensorProjector R q (n + 1)
  let P' := Matrix.reindex e.symm e.symm P
  have hclosed : IsUnit (Trace.firstTransposeUnbraided R) := isUnit_iff_exists_inv.mpr ⟨inv, hinv⟩
  obtain ⟨u, v, hpair, hfactor, _, _⟩ :=
    tensorProjector_top_tensors R q hq hquad hbraid hclosed (n + 1) (by omega) hn hne hnext
  let u' := u ∘ e
  let v' := v ∘ e
  have hpair' : v' ⬝ᵥ u' = 1 := by
    exact (e.sum_comp (fun b => v b * u b)).trans hpair
  have hfactor' : P' = vecMulVec u' v' := by
    ext a b
    change P (e a) (e b) = _
    rw [show P = vecMulVec u v from hfactor]
    rfl
  have hu : P' *ᵥ u' = u' := by
    rw [hfactor', vecMulVec_mulVec, hpair', MulOpposite.op_one, one_smul]
  have hv : v' ᵥ* P' = v' := by
    rw [hfactor', vecMul_vecMulVec, hpair', one_smul]
  have he : rightTensorWeight n P = Trace.rightTopWeight u' v' := by
    rw [show P = vecMulVec u v from hfactor]
    exact rightTensorWeight_factorization n u v
  have hInt : qInteger q (n + 1) ≠ 0 := by
    intro hz
    apply hn n (by omega)
    rw [Hecke.geometric, ← qInteger_succ_mul_pow q hq n, hz, zero_mul]
  let s := reindexedTensorHeckeSystem q hq R (n + 2) (rightTripleEquiv n) hquad hbraid
  have hP : Hecke.antisymmetrizer s.T (q ^ 2) (n + 1) = Trace.liftFirst (J := I) P' := by
    have h := (reindexedTensorHeckeSystem_blockProjector q hq R (n + 2)
      (rightTripleEquiv n) hquad hbraid 0 (n + 1)).trans (unshiftedTensorProjector_rightTriple R q n)
    simpa only [Hecke.System.shift, Nat.zero_add] using h
  have hR : s.originalGenerator q n = Hecke.lastLegBraid R := by
    rw [reindexedTensorHeckeSystem_originalGenerator]
    exact tensorAdjacent_last_rightTriple R n
  have hnext' : Hecke.antisymmetrizer s.T (q ^ 2) (n + 2) = 0 := by
    rw [reindexedTensorHeckeSystem_topProjector, hnext]
    exact map_zero (Matrix.reindexAlgEquiv K K (rightTripleEquiv n).symm)
  have hB := Hecke.rightTopWeight_of_vanishing_next hq n s P' R inv hinv hP hR hInt hn hnext' u' v' hu hv
  let c := q ^ (n + 1) / qInteger q (n + 1)
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hq) hInt
  rw [he, ← inv_div]
  change Trace.rightWeightOfInverse inv = c⁻¹ • Trace.rightTopWeight u' v'
  rw [hB, hpair', mul_one]
  change Trace.rightWeightOfInverse inv = c⁻¹ • c • Trace.rightWeightOfInverse inv
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

end QuantumCharacteristicIdentities
