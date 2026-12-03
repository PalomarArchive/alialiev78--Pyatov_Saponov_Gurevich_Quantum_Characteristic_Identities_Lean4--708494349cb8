module

public import QuantumCharacteristicIdentities.StandardPBWMonodromyLaurent
public import QuantumCharacteristicIdentities.ClassicalLimit
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The classical tensor monodromy correction is a sum of swaps -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped BigOperators

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

def coordinatePerm {m : ℕ} (s : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m → I) where
  toFun u j := u (s j)
  invFun u j := u (s.symm j)
  left_inv u := funext fun j => by simp
  right_inv u := funext fun j => by simp

/-- The operator permuting the tensor slots by precomposition. -/
def wordPermMatrix {m : ℕ} (s : Equiv.Perm (Fin m)) :
    Matrix (Fin m → I) (Fin m → I) K :=
  Equiv.Perm.permMatrix K (coordinatePerm (I := I) s)

omit [Fintype I] in
theorem wordPermMatrix_apply {m : ℕ} (s : Equiv.Perm (Fin m)) (u v : Fin m → I) :
    wordPermMatrix (K := K) s u v = if (fun j => u (s j)) = v then 1 else 0 := by
  simp [wordPermMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, coordinatePerm, eq_comm]

private theorem wordPermMatrix_mul {m : ℕ} (s t : Equiv.Perm (Fin m)) :
    wordPermMatrix (K := K) (I := I) (s * t) =
      wordPermMatrix s * wordPermMatrix t := by
  have he : coordinatePerm (I := I) (s * t) = coordinatePerm t * coordinatePerm s := rfl
  simp only [wordPermMatrix, he, Matrix.permMatrix_mul]

/-- The local braid at `q=1` simply swaps the adjacent tensor slots. -/
theorem tensorAdjacent_one_eq_wordSwap {m i : ℕ} (hi : i+1 < m) :
    tensorAdjacent (standardR (ι := I) (1 : K)) m i =
      wordPermMatrix (Equiv.swap (⟨i, by omega⟩ : Fin m) ⟨i+1, hi⟩) := by
  apply Matrix.ext
  intro u v
  rw [tensorAdjacent_apply_of_bound _ hi, wordPermMatrix_apply, standardR_one_apply]
  let x : Fin m := ⟨i, by omega⟩
  let y : Fin m := ⟨i+1, hi⟩
  change (if wordAgreeExceptPair i u v then (if (u x, u y) = (v y, v x) then 1 else 0) else 0) =
    if (fun j => u (Equiv.swap x y j)) = v then 1 else 0
  have hh : (fun j => u (Equiv.swap x y j)) = v ↔
      wordAgreeExceptPair i u v ∧ (u x, u y) = (v y, v x) := by
    constructor
    · intro h
      refine ⟨?_, Prod.ext ?_ ?_⟩
      · intro j hj hj'
        have hjx : j ≠ x := fun e => hj (congrArg Fin.val e)
        have hjy : j ≠ y := fun e => hj' (congrArg Fin.val e)
        exact (congrArg u (Equiv.swap_apply_of_ne_of_ne hjx hjy).symm).trans (congrFun h j)
      · simpa only [Equiv.swap_apply_right] using congrFun h y
      · simpa only [Equiv.swap_apply_left] using congrFun h x
    · rintro ⟨hw, h⟩
      funext j
      by_cases h₁ : j = x
      · subst j
        simpa only [Equiv.swap_apply_left] using congrArg Prod.snd h
      · by_cases h₂ : j = y
        · subst j
          simpa only [Equiv.swap_apply_right] using congrArg Prod.fst h
        · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
          exact hw j (fun h => h₁ (Fin.ext h)) (fun h => h₂ (Fin.ext h))
  simp only [hh]
  split_ifs <;> simp_all

noncomputable def classicalReverseBraid (n i : ℕ) : Matrix (Fin (n+1) → I) (Fin (n+1) → I) K :=
  tensorAdjacent (standardR (ι := I) (1 : K)) (n+1) (n-i)

def backIndex (n i : ℕ) : Fin (n+1) := Fin.ofNat (n+1) (n-i)
private def auxIndex (n a : ℕ) : Fin (n+1) := Fin.ofNat (n+1) (n-a+1)

private theorem classicalReverseBraid_eq (n i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
    classicalReverseBraid (K := K) (I := I) n i =
      wordPermMatrix (Equiv.swap (backIndex n i) (auxIndex n i)) := by
  have hb : n - i + 1 < n + 1 := by omega
  have h := tensorAdjacent_one_eq_wordSwap (K := K) (I := I) hb
  have h₁ : backIndex n i = ⟨n-i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h₂ : auxIndex n i = ⟨n-i+1, hb⟩ := Fin.ext (Nat.mod_eq_of_lt hb)
  rw [h₁, h₂]
  exact h

private theorem auxIndex_succ (n a : ℕ) (han : a < n) :
    auxIndex n (a+1) = backIndex n a := by
  unfold auxIndex backIndex
  congr 1
  omega

private theorem backIndex_ne (n a j : ℕ) (h₁ : 1 ≤ a) (h₂ : a+j+1 ≤ n) :
    backIndex n (a+j+1) ≠ backIndex n a := by
  intro h
  have hv := congrArg Fin.val h
  change (n-(a+j+1)) % (n+1) = (n-a) % (n+1) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem auxIndex_ne (n a j : ℕ) (h₁ : 1 ≤ a) (h₂ : a+j+1 ≤ n) :
    backIndex n (a+j+1) ≠ auxIndex n a := by
  intro h
  have hv := congrArg Fin.val h
  change (n-(a+j+1)) % (n+1) = (n-a+1) % (n+1) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem correction_eq_swap_sum (n a m : ℕ) (ha : 1 ≤ a) (ham : a+m ≤ n+1) :
    braidMonodromyCorrection (classicalReverseBraid (K := K) (I := I) n) a m =
      ∑ j ∈ Finset.range m, wordPermMatrix (Equiv.swap (backIndex n (a+j)) (auxIndex n a)) := by
  induction m generalizing a with
  | zero => simp [braidMonodromyCorrection]
  | succ m ih =>
    rw [braidMonodromyCorrection, ih (a+1) (by omega) (by omega),
      Finset.mul_sum, Finset.sum_mul, Finset.sum_range_succ']
    simp only [Nat.add_zero, classicalReverseBraid_eq n a ha (by omega)]
    rw [add_comm (wordPermMatrix (Equiv.swap (backIndex n a) (auxIndex n a)))]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have he : a+1+j = a+(j+1) := by omega
    rw [he, auxIndex_succ n a (by omega), ← wordPermMatrix_mul, ← wordPermMatrix_mul]
    congr 1
    rw [Equiv.swap_mul_swap_mul_swap (by exact backIndex_ne n a j ha (by omega))
      (by exact auxIndex_ne n a j ha (by omega)), Equiv.swap_comm]

/-- After specializing the Laurent parameter to one, the correction is a sum
of transpositions coupling each quantum slot with the last auxiliary slot. -/
theorem classicalMonodromyCorrection_eq_swap_sum (n : ℕ) :
    braidMonodromyCorrection (classicalReverseBraid (K := K) (I := I) n) 1 n =
      ∑ j ∈ Finset.range n,
        wordPermMatrix (Equiv.swap (backIndex n (1+j)) (Fin.last n)) := by
  rw [correction_eq_swap_sum n 1 n le_rfl (by omega)]
  have h : auxIndex n 1 = Fin.last n := by
    apply Fin.ext
    change (n-1+1) % (n+1) = n
    by_cases hn : n = 0
    · subst n
      rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases hn : n = 0
  · subst n
    simp
  · rw [h]

end QuantumCharacteristicIdentities.StandardPBW
