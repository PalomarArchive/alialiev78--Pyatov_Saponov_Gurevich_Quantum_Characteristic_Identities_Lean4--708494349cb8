module

public import QuantumCharacteristicIdentities.StandardPBWMonodromyLaurent
public import Mathlib.Data.Matrix.Composition
import Mathlib.RingTheory.Localization.FractionRing

/-! # Matrix-valued Laurent reflection equation representations -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Matrix
open scoped LaurentPolynomial Kronecker

noncomputable section

variable {K I : Type*} [Field K] [LinearOrder I] [Fintype I]

local notation "Cq" => K[T;T⁻¹]
local notation "R" => (standardLaurentBraid (K := K) (I := I))
local notation "W[" n "]" => (Fin n → I)
local notation "B[" n "]" => Matrix W[n] W[n] Cq

/-- Append the two auxiliary positions after the quantum positions. -/
def lastPairWordEquiv (n : ℕ) : (I × I) × W[n] ≃ W[n+2] where
  toFun p := Fin.snoc (Fin.snoc p.2 p.1.1) p.1.2
  invFun w := ((Fin.init w (Fin.last n), w (Fin.last (n+1))), Fin.init (Fin.init w))
  left_inv := by rintro ⟨⟨a,b⟩, u⟩; simp
  right_inv := by
    intro w
    dsimp only
    rw [Fin.snoc_init_self, Fin.snoc_init_self]

def lastSlotBlock (n : ℕ) : B[n+1] ≃+* Matrix I I B[n] :=
  (Matrix.reindexAlgEquiv Cq Cq (Fin.snocEquiv (fun _ : Fin (n+1) => I)).symm).trans
    (Matrix.compAlgEquiv I W[n] Cq Cq).symm

private def lastPairBlock (n : ℕ) :
    B[n+2] ≃+* Matrix (I × I) (I × I) B[n] :=
  (Matrix.reindexAlgEquiv Cq Cq (lastPairWordEquiv (I := I) n).symm).trans
    (Matrix.compAlgEquiv (I × I) W[n] Cq Cq).symm

@[simp] theorem lastSlotBlock_apply (n : ℕ) (M : B[n+1]) (a b : I) (u v : W[n]) :
    lastSlotBlock n M a b u v = M (Fin.snoc u a) (Fin.snoc v b) := rfl

@[simp] private theorem lastPairBlock_apply (n : ℕ) (M : B[n+2]) (a b c d : I) (u v : W[n]) :
    lastPairBlock n M (a,b) (c,d) u v =
      M (Fin.snoc (Fin.snoc u a) b) (Fin.snoc (Fin.snoc v c) d) := rfl

private def extendLast (n : ℕ) : B[n+1] →+* B[n+2] :=
  { toFun M := Matrix.reindexRingEquiv Cq (Fin.appendEquiv (n+1) 1)
      (M ⊗ₖ (1 : Matrix W[1] W[1] Cq))
    map_one' := by rw [Matrix.one_kronecker_one, map_one]
    map_zero' := by rw [Matrix.zero_kronecker, map_zero]
    map_add' M N := by rw [Matrix.add_kronecker, map_add]
    map_mul' M N := by rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul] }

private theorem extendLast_apply (n : ℕ) (M : B[n+1]) (u v : W[n+1]) (a b : I) :
    extendLast n M (Fin.snoc u a) (Fin.snoc v b) = if a = b then M u v else 0 := by
  rw [Fin.snoc_eq_append, Fin.snoc_eq_append]
  change Matrix.reindexRingEquiv Cq (Fin.appendEquiv (n+1) 1) _
    ((Fin.appendEquiv (n+1) 1) (u, Fin.cons a Fin.elim0))
    ((Fin.appendEquiv (n+1) 1) (v, Fin.cons b Fin.elim0)) = _
  simp [Matrix.coe_reindexRingEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Fin.cons_inj]

private theorem lastPairBlock_extendLast (n : ℕ) (M : B[n+1]) :
    lastPairBlock n (extendLast n M) = Reflection.firstLeg (lastSlotBlock n M) := by
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  apply Matrix.ext
  intro u v
  rw [lastPairBlock_apply, extendLast_apply, Reflection.firstLeg]
  by_cases h : b = d <;> simp [h]

private theorem map_extendLast {F : Type*} [Field F] (f : Cq →+* F) (n : ℕ) (M : B[n+1]) :
    (extendLast n M).map f = tensorRightLift (n+1) 1 (M.map f) := by
  apply Matrix.ext
  intro x y
  obtain ⟨⟨a,u⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+2) => I)).surjective x
  obtain ⟨⟨b,v⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+2) => I)).surjective y
  change f (extendLast n M (Fin.snoc u a) (Fin.snoc v b)) =
    tensorRightLift (n+1) 1 (M.map f) (Fin.snoc u a) (Fin.snoc v b)
  rw [extendLast_apply, Fin.snoc_eq_append, Fin.snoc_eq_append, tensorRightLift_apply]
  by_cases h : a = b <;> simp [h, Matrix.one_apply, Fin.cons_inj]

private theorem extendLast_adjacent (n i : ℕ) (hi : i + 1 < n + 1) :
    extendLast n (tensorAdjacent R (n+1) i) = tensorAdjacent R (n+2) i := by
  let f := algebraMap Cq (FractionRing Cq)
  have hm : Function.Injective (fun X : B[n+2] => X.map f) := by
    intro X Y h
    apply Matrix.ext
    intro a b
    exact IsFractionRing.injective Cq (FractionRing Cq)
      (congrFun (congrFun h a) b)
  apply hm
  dsimp only
  rw [map_extendLast, tensorAdjacent_map_coeff f, tensorAdjacent_map_coeff f]
  exact tensorRightLift_adjacent ((R).map f) (n+1) 1 i hi

private theorem lastPairBlock_adjacent (n : ℕ) :
    lastPairBlock n (tensorAdjacent R (n+2) n) = Reflection.scalarMatrix (A := B[n]) R := by
  let f := algebraMap Cq (FractionRing Cq)
  apply Matrix.ext
  rintro ⟨a,b⟩ ⟨c,d⟩
  apply Matrix.ext
  intro u v
  rw [lastPairBlock_apply]
  apply IsFractionRing.injective Cq (FractionRing Cq)
  have hmap := tensorAdjacent_map_coeff f R (n+2) n
  let x : W[n+2] := Fin.snoc (Fin.snoc u a) b
  let y : W[n+2] := Fin.snoc (Fin.snoc v c) d
  change (tensorAdjacent R (n+2) n).map f x y =
    f ((Reflection.scalarMatrix (A := B[n]) R) (a,b) (c,d) u v)
  rw [hmap, tensorAdjacent_apply_of_bound _ (by omega)]
  have hxy : wordAgreeExceptPair n x y ↔ u = v := by
    constructor
    · intro h
      funext j
      have hh := h j.castSucc.castSucc (by simp; omega) (by simp; omega)
      simpa [x, y] using hh
    · rintro rfl j hj hj'
      have hjn : j.val < n := by omega
      let k : Fin n := ⟨j.val, hjn⟩
      have he : k.castSucc.castSucc = j := Fin.ext rfl
      rw [← he]
      simp [x, y]
  simp only [hxy]
  have h₀ : (⟨n, by omega⟩ : Fin (n+2)) = (Fin.last n).castSucc := rfl
  have h₁ : (⟨n+1, by omega⟩ : Fin (n+2)) = Fin.last (n+1) := rfl
  simp only [h₀, h₁, x, y, Fin.snoc_castSucc, Fin.snoc_last, Matrix.map_apply]
  by_cases h : u = v <;> simp [h, Reflection.scalarMatrix, Matrix.algebraMap_matrix_apply]

noncomputable def shorterBraid (n i : ℕ) : B[n+1] :=
  tensorAdjacent R (n+1) (n-i)

/-- The Laurent monodromy written as an auxiliary matrix with tensor-operator entries. -/
noncomputable def laurentQuantumMonodromy (n : ℕ) : Matrix I I B[n] :=
  lastSlotBlock n (braidMonodromy (shorterBraid n) 1 n)

/-- The Laurent monodromy correction in the same auxiliary coordinates. -/
noncomputable def laurentQuantumMonodromyCorrection (n : ℕ) : Matrix I I B[n] :=
  lastSlotBlock n (braidMonodromyCorrection (shorterBraid n) 1 n)

private theorem extendLast_monodromy (n : ℕ) :
    extendLast n (braidMonodromy (shorterBraid n) 1 n) =
      braidMonodromy (laurentReverseTensorBraid (F := K) (I := I) n) 1 n := by
  have step (a k : ℕ) (ha : 1 ≤ a) (hak : a + k ≤ n+1) :
      extendLast n (braidMonodromy (shorterBraid n) a k) =
        braidMonodromy (laurentReverseTensorBraid (F := K) (I := I) n) a k := by
    induction k generalizing a with
    | zero => simp [braidMonodromy]
    | succ k ih =>
      simp only [braidMonodromy, map_mul, ih (a+1) (by omega) (by omega), shorterBraid,
        laurentReverseTensorBraid, extendLast_adjacent n (n-a) (by omega)]
  exact step 1 n le_rfl (by omega)

set_option maxHeartbeats 600000 in
/-- The auxiliary Laurent matrix satisfies the universal reflection equation. -/
theorem laurentQuantumMonodromy_satisfies (n : ℕ) :
    Reflection.Satisfies R (laurentQuantumMonodromy (K := K) (I := I) n) := by
  have hlift := congrArg (lastPairBlock (K := K) (I := I) n)
    (laurentTensorMonodromy_reflection (F := K) (I := I) n)
  rw [← extendLast_monodromy] at hlift
  simp only [map_mul, lastPairBlock_extendLast, laurentReverseTensorBraid, Nat.sub_zero,
    lastPairBlock_adjacent] at hlift
  exact hlift

/-- The monodromy representation on matrices acting on the quantum tensor slots. -/
noncomputable def laurentQuantumMonodromyHom (n : ℕ) :
    Reflection.Algebra R →ₐ[Cq] B[n] :=
  Reflection.lift R (laurentQuantumMonodromy n) (laurentQuantumMonodromy_satisfies n)

theorem laurentQuantumMonodromy_eq_one_add_correction (n : ℕ) :
    laurentQuantumMonodromy (K := K) (I := I) n =
      1 + unitDelta (laurentParameter (K := K)) • laurentQuantumMonodromyCorrection n := by
  have h := braidMonodromy_eq_one_add_correction (shorterBraid (K := K) (I := I) n) 1 n
    (unitDelta (laurentParameter (K := K))) (by
      intro i hi hin
      simp only [shorterBraid, laurentBraid_eq_unitBraid]
      exact unitTensorAdjacent_hecke (I := I) laurentParameter (n := n + 1) (i := n-i) (by omega))
  rw [laurentQuantumMonodromy, laurentQuantumMonodromyCorrection, h, map_add, map_one]
  rfl

@[simp] theorem laurentQuantumMonodromyHom_generator (n : ℕ) (a b : I) :
    laurentQuantumMonodromyHom n (Reflection.generators R a b) =
      laurentQuantumMonodromy (K := K) n a b :=
  Reflection.lift_generators _ _ _ _ _

end

end QuantumCharacteristicIdentities.StandardPBW
