module

public import QuantumCharacteristicIdentities.RTT
public import QuantumCharacteristicIdentities.RTTTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Braided and unbraided forms of the RTT relation -/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT

variable {K I A : Type*} [CommRing K] [Fintype I] [DecidableEq I] [Ring A] [_root_.Algebra K A]

theorem pairMatrix_eq_liftFirst_mul_liftSecond (X Y : Matrix I I A) :
    pairMatrix X Y = Trace.liftFirst X * Trace.liftSecond Y := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [pairMatrix, Trace.liftFirst, Trace.liftSecond, Matrix.mul_apply, Fintype.sum_prod_type,
    ite_mul, mul_ite]

theorem liftSecond_mul_liftFirst_apply (X Y : Matrix I I A) (a b : I × I) :
    (Trace.liftSecond X * Trace.liftFirst Y : Matrix (I × I) (I × I) A) a b =
      X a.2 b.2 * Y a.1 b.1 := by
  rcases a with ⟨a,c⟩
  rcases b with ⟨b,d⟩
  simp [Trace.liftFirst, Trace.liftSecond, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul,
    mul_ite]

/-- Multiplying the braided RTT equation by the tensor flip gives the
unbraided equation used in the quantum trace calculation. -/
theorem satisfies_iff_unbraided (R : Matrix (I × I) (I × I) K) (T : Matrix I I A) :
    Satisfies R T ↔ Trace.SatisfiesRTT R T := by
  have left (a b : I × I) :
      (Trace.mapScalar (Trace.unbraid R) * Trace.liftFirst T * Trace.liftSecond T :
        Matrix (I × I) (I × I) A) a b =
        (Reflection.scalarMatrix R * pairMatrix T T : Matrix (I × I) (I × I) A) a.swap b := by
    rw [Matrix.mul_assoc, ← pairMatrix_eq_liftFirst_mul_liftSecond]
    rfl
  have right (a b : I × I) :
      (Trace.liftSecond T * Trace.liftFirst T * Trace.mapScalar (Trace.unbraid R) :
        Matrix (I × I) (I × I) A) a b =
        (pairMatrix T T * Reflection.scalarMatrix R : Matrix (I × I) (I × I) A) a.swap b := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    conv_rhs =>
      rw [← (Equiv.prodComm I I).sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [liftSecond_mul_liftFirst_apply]
    rfl
  constructor
  · intro h
    ext a b
    rw [left, right, h.eq]
  · intro h
    change Reflection.scalarMatrix R * pairMatrix T T = pairMatrix T T * Reflection.scalarMatrix R
    ext a b
    rw [← show a.swap.swap = a from rfl, ← left, ← right, h]

end QuantumCharacteristicIdentities.RTT
