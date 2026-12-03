module

public import QuantumCharacteristicIdentities.RTT
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.StdBasis

/-! # Linear independence of the RTT generators -/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

/-- The degree-one generators of the RTT algebra are linearly independent.
Sending them to the coordinate basis of a square-zero ideal respects all
the homogeneous quadratic relations. -/
theorem generators_linearIndependent (R : Matrix (I × I) (I × I) K) :
    LinearIndependent K (fun a : I × I => generators R a.1 a.2) := by
  let M := I × I → K
  let A := TrivSqZeroExt K M
  let T : Matrix I I A := fun i j => TrivSqZeroExt.inr (Pi.single (i,j) 1)
  have hzero : pairMatrix T T = 0 := by
    apply Matrix.ext
    intro a b
    exact TrivSqZeroExt.inr_mul_inr (R := K) (M := M) _ _
  have h : Satisfies R T := by
    change Commute _ (pairMatrix T T)
    rw [hzero]
    exact Commute.zero_right _
  let f := (TrivSqZeroExt.sndHom (R := K) (M := M)).comp (RTT.lift R T h).toLinearMap
  have hf : (fun a : I × I => f (generators R a.1 a.2)) = fun a => Pi.single a (1 : K) := by
    funext a
    change TrivSqZeroExt.snd (RTT.lift R T h (generators R a.1 a.2)) = Pi.single a 1
    rw [lift_generators]
    rfl
  apply LinearIndependent.of_comp f
  change LinearIndependent K (fun a : I × I => f (generators R a.1 a.2))
  rw [hf]
  exact Pi.linearIndependent_single_one (I × I) K

end QuantumCharacteristicIdentities.RTT
