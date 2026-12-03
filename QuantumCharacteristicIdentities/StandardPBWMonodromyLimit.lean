module

public import QuantumCharacteristicIdentities.StandardPBWMonodromyRepresentation
public import QuantumCharacteristicIdentities.StandardPBWClassicalSwap
public import QuantumCharacteristicIdentities.StandardMonodromyClassical
import Mathlib.Data.Fin.Rev

/-! # Classical limit of the Laurent monodromy representation -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped LaurentPolynomial BigOperators

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

/-- At parameter one, the matrix entries of the monodromy correction act
as the sum of one-site matrix units on the quantum tensor slots. -/
theorem laurentQuantumMonodromyCorrection_eval (n : ℕ) (a b : I) :
    (laurentQuantumMonodromyCorrection (K := K) n a b).map
        (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)) =
      ClassicalMonodromy.coproductUnit (K := K) (Finset.univ : Finset (Fin n)) (a,b) := by
  let f := LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
  let r := shorterBraid (K := K) (I := I) n
  have hr : (fun j => (r j).map f) = classicalReverseBraid (K := K) (I := I) n := by
    funext j
    dsimp only [r, shorterBraid, classicalReverseBraid, f]
    rw [tensorAdjacent_map_coeff (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)),
      standardLaurentBraid_evaluate, Units.val_one]
  have hm := map_braidMonodromyCorrection f.mapMatrix r 1 n
  change (braidMonodromyCorrection r 1 n).map f =
    braidMonodromyCorrection (fun j => (r j).map f) 1 n at hm
  rw [hr, classicalMonodromyCorrection_eq_swap_sum] at hm
  apply Matrix.ext
  intro u v
  change f (lastSlotBlock n (braidMonodromyCorrection r 1 n) a b u v) = _
  rw [lastSlotBlock_apply]
  change (braidMonodromyCorrection r 1 n).map f
    (Fin.snoc u a) (Fin.snoc v b) = _
  rw [hm, Matrix.sum_apply, ClassicalMonodromy.coproductUnit, Matrix.sum_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [← Equiv.sum_comp (Fin.revPerm : Fin n ≃ Fin n)
    (fun j => ClassicalMonodromy.siteUnit (K := K) j (a,b) u v)]
  apply Finset.sum_congr rfl
  intro j _
  have hh : backIndex n (1 + j.val) = (Fin.rev j).castSucc := by
    apply Fin.ext
    change (n - (1 + j.val)) % (n+1) = n - (j.val+1)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hh, wordPermMatrix_apply]
  exact ClassicalMonodromy.siteUnit_swap_snoc (K := K) _ a b u v

end QuantumCharacteristicIdentities.StandardPBW
