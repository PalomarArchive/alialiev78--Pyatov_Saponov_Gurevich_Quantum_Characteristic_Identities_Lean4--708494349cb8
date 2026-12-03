module

public import QuantumCharacteristicIdentities.RightTrace
public import QuantumCharacteristicIdentities.StandardRightTrace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The product of the standard quantum trace weights -/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K : Type*} [Field K] {N : ℕ}

/-- The two inverse-contraction weights of the standard braiding multiply
 to `q⁻²ᴺ` times the identity. This gives the scalar for the inverse-adjoined
 RTT antipode. -/
theorem standard_weight_product (q : K) (hq : q ≠ 0)
    (inv : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hInv : inv * standardRPartialTranspose q = 1) :
    Trace.weightOfInverse inv * Trace.rightWeightOfInverse inv =
      ((q ^ (2 * N))⁻¹ : K) • (1 : Matrix (Fin N) (Fin N) K) := by
  have hC : Trace.weightOfInverse inv = Matrix.diagonal (standardCEntry q) :=
    standardR_weight_of_inverse_eq q (standardCEntry q) inv hInv (standardCEntry_balance q hq)
  have hB : Trace.rightWeightOfInverse inv = Matrix.diagonal (fun i => standardCEntry q i.rev) :=
    standardR_right_weight_of_inverse q hq inv hInv
  rw [hC, hB, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [standardCEntry, standardCEntry, ← zpow_add₀ hq, ← zpow_natCast, ← zpow_neg]
    congr 1
    have hNat : i.rev.val + i.val + 1 = N := by
      rw [Fin.val_rev]
      have hi := i.isLt
      omega
    have hInt : (i.rev.val : ℤ) + (i.val : ℤ) + 1 = (N : ℤ) := by exact_mod_cast hNat
    omega
  · simp [hij]

/-- The inverse partial transpose of the standard braiding. -/
noncomputable def standardClosedInverse (q : K) (N : ℕ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  (standardRPartialTranspose q)⁻¹

theorem standardClosedInverse_mul (q : K) (hq : q ≠ 0) (N : ℕ) :
    standardClosedInverse q N * Trace.firstTransposeUnbraided (standardR q) = 1 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (standardR_closed (ι := Fin N) q hq)
  exact Matrix.nonsing_inv_mul _ h

theorem mul_standardClosedInverse (q : K) (hq : q ≠ 0) (N : ℕ) :
    Trace.firstTransposeUnbraided (standardR q) * standardClosedInverse q N = 1 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (standardR_closed (ι := Fin N) q hq)
  exact Matrix.mul_nonsing_inv _ h

end QuantumCharacteristicIdentities
