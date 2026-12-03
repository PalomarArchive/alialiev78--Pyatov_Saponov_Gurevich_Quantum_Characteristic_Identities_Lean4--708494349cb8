module

public import QuantumCharacteristicIdentities.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Ring

/-!
# The trace weight from the top antisymmetrizer

The rank-one factorization of the top projector converts the first-leg
compression (2.19) to the Markov normalization (2.24). This realizes the
contraction appearing in (2.23) of Gurevich–Pyatov–Saponov.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

abbrev TripleIndex (I J : Type*) := I × (I × J)

/-- Append the antisymmetric tensor to a vector on the first leg. -/
def insertTop (u : I × J → K) : Matrix (TripleIndex I J) I K :=
  fun a i => if a.1 = i then u a.2 else 0

/-- Contract the final legs with the dual antisymmetric tensor. -/
def removeTop (v : I × J → K) : Matrix I (TripleIndex I J) K :=
  fun i a => if i = a.1 then v a.2 else 0

/-- The first-two-leg operator on a tensor with remaining legs indexed by `J`. -/
def firstTwo (R : Matrix (I × I) (I × I) K) : Matrix (TripleIndex I J) (TripleIndex I J) K :=
  fun a b => if a.2.2 = b.2.2 then R (a.1, a.2.1) (b.1, b.2.1) else 0

omit [DecidableEq J] in
theorem removeTop_insertTop (u v : I × J → K) (h : ∑ t, v t * u t = 1) :
    removeTop v * insertTop u = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simpa [removeTop, insertTop] using h
    · simp [removeTop, insertTop, hij]
  · intro a _ hai
    simp [removeTop, Ne.symm hai]
  · simp

private theorem removeTop_firstTwo_apply (R : Matrix (I × I) (I × I) K) (v : I × J → K)
    (i : I) (b : TripleIndex I J) :
    (removeTop v * firstTwo (J := J) R) i b = ∑ a, v (a, b.2.2) * R (i, a) (b.1, b.2.1) := by
  simp [Matrix.mul_apply, removeTop, firstTwo, Fintype.sum_prod_type, ite_mul, mul_ite]

/-- The partial trace with weight `u v` is the corresponding rectangular contraction. -/
theorem removeTop_firstTwo_insertTop (R : Matrix (I × I) (I × I) K) (u v : I × J → K) :
    removeTop v * firstTwo R * insertTop u = partial₂ (topWeight u v) R := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [removeTop_firstTwo_apply, insertTop, ite_true, Fintype.sum_prod_type,
      partial₂, topWeight, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro s _
    ring
  · intro a _ haj
    simp [insertTop, haj]
  · simp

theorem partial₂_topWeight_eq_smul_one (R : Matrix (I × I) (I × I) K) (u v : I × J → K)
    (z : K) (h : ∑ t, v t * u t = 1)
    (hcompress : let P := insertTop u * removeTop v
      P * firstTwo R * P = z • P) :
    partial₂ (topWeight u v) R = z • (1 : Matrix I I K) := by
  let F := insertTop u
  let G := removeTop v
  have hGF : G * F = 1 := removeTop_insertTop u v h
  have hc : (F * G) * firstTwo R * (F * G) = z • (F * G) := hcompress
  have eq := congrArg (fun M => G * M * F) hc
  have hl : G * ((F * G) * firstTwo R * (F * G)) * F = G * firstTwo R * F := by
    calc
      _ = (G * F) * (G * firstTwo R * F) * (G * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hGF, Matrix.one_mul, Matrix.mul_one]
  have hr : G * (z • (F * G)) * F = z • (1 : Matrix I I K) := by
    calc
      _ = z • ((G * F) * (G * F)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [hGF, Matrix.one_mul]
  rw [hl, hr] at eq
  rw [← removeTop_firstTwo_insertTop]
  exact eq

/-- Closedness and the top-projector compression give the trade-off between the
normalized Levi-Civita contraction and the quantum trace weight. -/
theorem weightOfInverse_eq_inv_smul_topWeight (R inv : Matrix (I × I) (I × I) K)
    (hInv : inv * firstTransposeUnbraided R = 1) (u v : I × J → K)
    (z : K) (hz : z ≠ 0) (h : ∑ t, v t * u t = 1)
    (hcompress : let P := insertTop u * removeTop v
      P * firstTwo R * P = z • P) :
    weightOfInverse inv = z⁻¹ • topWeight u v := by
  apply weightOfInverse_eq_of_markov R inv hInv
  rw [partial₂_scale_weight, partial₂_topWeight_eq_smul_one R u v z h hcompress,
    smul_smul, inv_mul_cancel₀ hz, one_smul]

end QuantumCharacteristicIdentities.Trace
