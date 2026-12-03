module

public import QuantumCharacteristicIdentities.Trace
import Mathlib.Data.Matrix.Basis

/-! # Conjugation by the braiding and the two-leg quantum trace -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Fintype I]

/-- The tensor square of the matrix defining the quantum trace. -/
def tensorWeight (C : Matrix I I K) : Matrix (I × I) (I × I) K :=
  fun a b => C a.1 b.1 * C a.2 b.2

theorem weighted_tensorWeight (C : Matrix I I K) (M : Matrix (I × I) (I × I) A) :
    weighted (tensorWeight C) M = weighted C (partial₂ C M) := by
  simp only [weighted, tensorWeight, partial₂, Fintype.sum_prod_type, map_mul,
    Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

variable [DecidableEq I]

private theorem weighted_scalarDiag_mul (C : Matrix I I K) (X : Matrix I I A) (a : A) :
    weighted C (scalarDiag a * X) = a * weighted C X := by
  simp only [weighted, scalarDiag, Matrix.mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, Algebra.commutes, mul_assoc]

private theorem lifted_single_mul_mul_lifted_single (R : Matrix (I × I) (I × I) K)
    (a b c d x y j i : I) :
    (liftFirst (Matrix.single a b 1 : Matrix I I K) * R *
      liftFirst (Matrix.single c d 1 : Matrix I I K) : Matrix (I × I) (I × I) K) (x, j) (y, i) =
      if x = a then if y = d then R (b, j) (c, i) else 0 else 0 := by
  by_cases hx : a = x <;> by_cases hy : d = y <;>
    simp [Matrix.mul_apply, liftFirst, Matrix.single, Fintype.sum_prod_type, ite_mul, mul_ite,
      hx, hy, show x = a ↔ a = x from eq_comm, show y = d ↔ d = y from eq_comm]

private theorem eq_zero_of_test_around_braiding (R inv D : Matrix (I × I) (I × I) K)
    (hInv : inv * firstTransposeUnbraided R = 1)
    (h : ∀ X Y : Matrix I I K, weighted D (liftFirst Y * R * liftFirst X) = 0) :
    D = 0 := by
  ext ⟨d, i⟩ ⟨a, j⟩
  let col : Matrix (I × I) Unit K := fun t _ => D (d, t.2) (a, t.1)
  have hcol : firstTransposeUnbraided R * col = 0 := by
    ext ⟨c, b⟩ ⟨⟩
    have he := h (Matrix.single c d 1) (Matrix.single a b 1)
    simp only [weighted, Fintype.sum_prod_type, lifted_single_mul_mul_lifted_single,
      Algebra.algebraMap_self, RingHom.id_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
    change (∑ t : I × I, R (b, t.1) (c, t.2) * D (d, t.2) (a, t.1)) = 0
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa only [mul_comm] using he
  have hz : col = 0 := by
    rw [← Matrix.one_mul col, ← hInv, Matrix.mul_assoc, hcol, Matrix.mul_zero]
  exact congrArg (fun M : Matrix (I × I) Unit K => M (j, i) ()) hz

omit [Fintype I] [DecidableEq I] in
private theorem mapScalar_self (M : Matrix I I K) : mapScalar (A := K) M = M := by
  ext i j
  simp [mapScalar]

section Ring

variable {F J : Type*} [CommRing F] [Fintype J] [DecidableEq J]

/-- Equation (2.13) follows from the two signs of (2.14) and closedness.
Testing the trace against matrices supported on each exterior leg index
separates all the entries of the candidate commutator. -/
theorem tensorWeight_commutes_of_hecke
    (R S inv : Matrix (J × J) (J × J) F) (δ : F)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (hS : S = R - δ • 1) :
    Commute R (tensorWeight (weightOfInverse inv)) := by
  let C := weightOfInverse inv
  let W := tensorWeight C
  have hforward (X : Matrix J J F) :
      partial₂ C (R * liftFirst X * S) = scalarDiag (weighted C X) := by
    simpa only [mapScalar_self] using forward_conjugation_of_closed R S inv hRS hSR hLeft hRight hBraid X
  have hmarkov : partial₂ C R = 1 := by
    simpa only [mapScalar_self] using
      (partial₂_R_eq_one_of_closed (A := F) R inv hRight)
  have hreverse (X : Matrix J J F) :
      partial₂ C (S * liftFirst X * R) = scalarDiag (weighted C X) :=
    (reverse_conjugation_of_hecke C X R S δ hS hmarkov).trans (hforward X)
  have hD : S * W - W * S = 0 := by
    apply eq_zero_of_test_around_braiding R inv _ hLeft
    intro X Y
    let M := liftFirst Y * R * liftFirst X
    have ht (a b : Matrix (J × J) (J × J) F) :
        Matrix.trace (a * b) = weighted a b := by
      rw [← trace_mapScalar_mul, mapScalar_self]
    have hMS : weighted W (M * S) = weighted C Y * weighted C X := by
      change weighted W (liftFirst Y * R * liftFirst X * S) = _
      rw [weighted_tensorWeight, Matrix.mul_assoc (liftFirst Y) R,
        Matrix.mul_assoc (liftFirst Y) (R * liftFirst X),
        partial₂_liftFirst_mul, hforward, weighted_mul_scalarDiag]
    have hSM : weighted W (S * M) = weighted C Y * weighted C X := by
      change weighted W (S * (liftFirst Y * R * liftFirst X)) = _
      rw [weighted_tensorWeight, ← Matrix.mul_assoc S, ← Matrix.mul_assoc S,
        partial₂_mul_liftFirst, hreverse, weighted_scalarDiag_mul]
    have htraceMS : Matrix.trace ((S * W) * M) = weighted W (M * S) := by
      calc
        _ = Matrix.trace (S * (W * M)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((W * M) * S) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (W * (M * S)) := by rw [Matrix.mul_assoc]
        _ = _ := ht _ _
    have htraceSM : Matrix.trace ((W * S) * M) = weighted W (S * M) := by
      rw [Matrix.mul_assoc]
      exact ht _ _
    change weighted (S * W - W * S) M = 0
    rw [← ht, Matrix.sub_mul, Matrix.trace_sub, htraceMS, htraceSM, hMS, hSM, sub_self]
  have hSW : S * W = W * S := sub_eq_zero.mp hD
  change R * W = W * R
  calc
    R * W = R * (W * S) * R := by simp only [Matrix.mul_assoc, hSR, Matrix.mul_one]
    _ = R * (S * W) * R := by rw [hSW]
    _ = W * R := by rw [← Matrix.mul_assoc R S, hRS, Matrix.one_mul]

end Ring

/-- Equation (2.15), using cyclicity only with scalar matrices of the
base ring even when the coefficient algebra is noncommutative. -/
theorem weighted_tensorWeight_conjugation (C : Matrix I I K)
    (R S : Matrix (I × I) (I × I) K)
    (hSR : S * R = 1) (hR : Commute R (tensorWeight C))
    (X : Matrix (I × I) (I × I) A) :
    weighted (tensorWeight C) (mapScalar R * X * mapScalar S) =
      weighted (tensorWeight C) X := by
  have hWSR : S * (tensorWeight C * R) = tensorWeight C := by
    rw [← hR.eq, ← Matrix.mul_assoc, hSR, Matrix.one_mul]
  rw [← trace_mapScalar_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← scalar_left_trace_cyclic S, ← Matrix.mul_assoc, ← mapScalar_mul,
    ← mapScalar_mul, hWSR, trace_mapScalar_mul]

end QuantumCharacteristicIdentities.Trace
