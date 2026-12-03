module

public import QuantumCharacteristicIdentities.EvenRankTensor
public import QuantumCharacteristicIdentities.RankOneCaps
public import QuantumCharacteristicIdentities.CharacteristicRankOne

/-! # Placement of the top projector next to a single free leg -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

private theorem tensorHeadLift_entry (n : ℕ) (M : Matrix (Fin n → I) (Fin n → I) K)
    (u v : Fin (n + 1) → I) :
    tensorHeadLift n M u v = if u 0 = v 0 then M (Fin.tail u) (Fin.tail v) else 0 := by
  simpa only [Fin.cons_self_tail, Matrix.one_apply, ite_mul, one_mul, zero_mul] using
    tensorHeadLift_apply n M (u 0) (v 0) (Fin.tail u) (Fin.tail v)

private theorem tensorHeadLift_smul (n : ℕ) (x : K) (M : Matrix (Fin n → I) (Fin n → I) K) :
    tensorHeadLift n (x • M) = x • tensorHeadLift n M := by
  ext u v
  simp only [tensorHeadLift_entry, Matrix.smul_apply]
  split <;> simp

private def tensorHeadLiftAlgHom (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) K →ₐ[K] Matrix (Fin (n + 1) → I) (Fin (n + 1) → I) K where
  toFun := tensorHeadLift n
  map_one' := tensorHeadLift_one n
  map_mul' := tensorHeadLift_mul n
  map_zero' := by
    ext u v
    simp [tensorHeadLift_entry]
  map_add' := by
    intro M N
    ext u v
    simp only [tensorHeadLift_entry, Matrix.add_apply]
    split <;> simp
  commutes' := by
    intro x
    simp only [Algebra.algebraMap_eq_smul_one, tensorHeadLift_smul, tensorHeadLift_one]

/-- The shifted projector on the last `n` positions is the ordinary
tensor-degree `n` projector with the first position left untouched. -/
theorem tensorHeadLift_projector (R : Matrix (I × I) (I × I) K) (q : K) (n : ℕ) :
    tensorHeadLift n (tensorProjector R q n) =
      Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (n + 1) i) (q ^ 2) 1 n := by
  change tensorHeadLiftAlgHom n (tensorProjector R q n) = _
  unfold tensorProjector Hecke.blockProjector
  rw [Hecke.antisymmetrizer_map]
  apply Hecke.antisymmetrizer_congr
  intro i hi
  rw [map_smul]
  change (-q) • tensorHeadLift n (tensorAdjacent R n i) = _
  rw [tensorHeadLift_tensorAdjacent, Nat.add_comm i 1]

/-- Coordinates of the first two tensor legs and the remaining word. -/
def newtonTripleEquiv (n : ℕ) : (I × (I × (Fin n → I))) ≃ (Fin (n + 2) → I) :=
  (Equiv.prodCongr (Equiv.refl I) (Fin.consEquiv (fun _ : Fin (n + 1) => I))).trans
    (Fin.consEquiv (fun _ : Fin (n + 2) => I))

/-- In the coordinates used by the compression formula, the first
generator is exactly the elementary two-leg braid. -/
theorem tensorAdjacent_first_newtonTriple (R : Matrix (I × I) (I × I) K) (n : ℕ) :
    Matrix.reindex (newtonTripleEquiv (I := I) n).symm (newtonTripleEquiv (I := I) n).symm
      (tensorAdjacent R (n + 2) 0) = Trace.firstTwo R := by
  ext ⟨a, b, u⟩ ⟨c, d, v⟩
  change R (a, b) (c, d) * (1 : Matrix (Fin n → I) (Fin n → I) K) u v =
    if u = v then R (a, b) (c, d) else 0
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Reindex the canonical shifted top projector into the coordinates of
Newton's first-leg compression. -/
theorem shiftedTensorProjector_newtonTriple (R : Matrix (I × I) (I × I) K) (q : K) (n : ℕ) :
    Matrix.reindex (newtonTripleEquiv (I := I) n).symm (newtonTripleEquiv (I := I) n).symm
      (Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (n + 2) i) (q ^ 2) 1 (n + 1)) =
    liftLast (I := I) (Matrix.reindex (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm (tensorProjector R q (n + 1))) := by
  rw [← tensorHeadLift_projector]
  ext ⟨a, b, u⟩ ⟨c, d, v⟩
  change tensorHeadLift (n + 1) (tensorProjector R q (n + 1))
      (Fin.cons a (Fin.cons b u)) (Fin.cons c (Fin.cons d v)) =
    if a = c then tensorProjector R q (n + 1) (Fin.cons b u) (Fin.cons d v) else 0
  rw [tensorHeadLift_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- Concatenate a head-and-tail top block followed by the free final leg. -/
def characteristicTripleEquiv (n : ℕ) : ((I × (Fin n → I)) × I) ≃ (Fin (n + 2) → I) :=
  (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n + 1) => I)) (Equiv.refl I)).trans
    ((Equiv.prodComm (Fin (n + 1) → I) I).trans (Fin.snocEquiv (fun _ : Fin (n + 2) => I)))

/-- Express the last block, indexed by a tail and its last leg, in the
head-and-tail coordinates of the top tensor. -/
def shiftedTopIndexEquiv (n : ℕ) : ((Fin n → I) × I) ≃ I × (Fin n → I) :=
  (Equiv.prodComm (Fin n → I) I).trans
    ((Fin.snocEquiv (fun _ : Fin (n + 1) => I)).trans (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm)

/-- In characteristic coordinates, the unshifted tensor projector is the
ordinary first-block lift of the canonical top. -/
theorem unshiftedTensorProjector_characteristicTriple (R : Matrix (I × I) (I × I) K) (q : K) (n : ℕ) :
    Matrix.reindex (characteristicTripleEquiv (I := I) n).symm (characteristicTripleEquiv (I := I) n).symm
      (Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (n + 2) i) (q ^ 2) 0 (n + 1)) =
    Trace.liftFirst (J := I) (Matrix.reindex (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm (tensorProjector R q (n + 1))) := by
  rw [← tensorRightLift_projector R q (n + 1) 1]
  ext ⟨⟨a, u⟩, b⟩ ⟨⟨c, v⟩, d⟩
  change tensorRightLift (n + 1) 1 (tensorProjector R q (n + 1))
      (Fin.snoc (Fin.cons a u) b) (Fin.snoc (Fin.cons c v) d) =
    if b = d then tensorProjector R q (n + 1) (Fin.cons a u) (Fin.cons c v) else 0
  have h (w : Fin (n + 1) → I) (x : I) : Fin.append w (fun _ : Fin 1 => x) = Fin.snoc w x :=
    Fin.append_right_eq_snoc _ _
  rw [← h, ← h, tensorRightLift_apply, Matrix.one_apply]
  have hc : (fun _ : Fin 1 => b) = (fun _ : Fin 1 => d) ↔ b = d := by
    exact ⟨fun he => congrFun he 0, fun he => congrArg (fun x _ => x) he⟩
  simp only [hc, mul_ite, mul_one, mul_zero]

/-- In characteristic coordinates, the shifted tensor projector is the
same canonical top acting on the final block. -/
theorem shiftedTensorProjector_characteristicTriple (R : Matrix (I × I) (I × I) K) (q : K) (n : ℕ) :
    Matrix.reindex (characteristicTripleEquiv (I := I) n).symm (characteristicTripleEquiv (I := I) n).symm
      (Hecke.blockProjector (fun i => (-q) • tensorAdjacent R (n + 2) i) (q ^ 2) 1 (n + 1)) =
    shiftedTopOperator (shiftedTopIndexEquiv n)
      (Matrix.reindex (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm
        (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm (tensorProjector R q (n + 1))) := by
  rw [← tensorHeadLift_projector]
  ext ⟨⟨a, u⟩, b⟩ ⟨⟨c, v⟩, d⟩
  have h (w : Fin n → I) (x : I) :
      (Fin.consEquiv (fun _ : Fin (n + 1) => I)) (shiftedTopIndexEquiv n (w, x)) = Fin.snoc w x := by
    simp only [shiftedTopIndexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  simp only [shiftedTopOperator, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, h]
  change tensorHeadLift (n + 1) (tensorProjector R q (n + 1))
      (Fin.snoc (Fin.cons a u) b) (Fin.snoc (Fin.cons c v) d) =
    if a = c then tensorProjector R q (n + 1) (Fin.snoc u b) (Fin.snoc v d) else 0
  rw [← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons, tensorHeadLift_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]

end QuantumCharacteristicIdentities
