module

public import QuantumCharacteristicIdentities.StandardClosed
public import QuantumCharacteristicIdentities.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The two quantum trace normalizations for the standard braiding

The inverse partial transpose in Gurevich–Pyatov–Saponov (1997) gives a
multiple of the explicit diagonal matrix in Pyatov–Saponov (1995).
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {N : ℕ}

/-- The standard instance of the 1997 closure weight is `q⁻ᴺ • D`, where `D`
is the diagonal matrix of (2.4) of the 1995 paper. -/
theorem standardTraceWeight_eq (q : K) (hq : q ≠ 0) :
    Trace.weightOfInverse (standardRPartialTranspose (ι := Fin N) q)⁻¹ =
      (q ^ N)⁻¹ • Matrix.diagonal (standardDEntry q) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (standardR_closed (ι := Fin N) q hq)
  exact standardR_weight_of_inverse q hq _ (Matrix.nonsing_inv_mul _ h)


/-- The closedness weight is Markov-normalized on the standard braiding. -/
theorem standardTraceWeight_markov (q : K) (hq : q ≠ 0) :
    Trace.partial₂ (Trace.weightOfInverse (standardRPartialTranspose (ι := Fin N) q)⁻¹)
      (standardR q) = (1 : Matrix (Fin N) (Fin N) K) := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (standardR_closed (ι := Fin N) q hq)
  have h' : Trace.firstTransposeUnbraided (standardR (ι := Fin N) q) *
      (standardRPartialTranspose q)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
  simpa [Trace.mapScalar] using (Trace.partial₂_R_eq_one_of_closed (A := K) _ _ h')

/-- The explicit quantum trace of (2.4) of Pyatov–Saponov (1995). -/
def standardTrace1995 (q : K) (X : Matrix (Fin N) (Fin N) A) : A :=
  Trace.weighted (Matrix.diagonal (standardDEntry q)) X

/-- The closedness-normalized quantum trace of (2.9) of Gurevich–Pyatov–Saponov (1997). -/
noncomputable def standardTrace1997 (q : K) (X : Matrix (Fin N) (Fin N) A) : A :=
  Trace.weighted (Trace.weightOfInverse (standardRPartialTranspose q)⁻¹) X

theorem standardTrace1997_eq (q : K) (hq : q ≠ 0) (X : Matrix (Fin N) (Fin N) A) :
    standardTrace1997 q X = algebraMap K A (q ^ N)⁻¹ * standardTrace1995 q X := by
  rw [standardTrace1997, standardTraceWeight_eq q hq, Trace.weighted_scale, standardTrace1995]

/-- The power sums of (2.6) of the 1995 paper use an additional factor of
`q` relative to the trace of (2.9) of the 1997 paper. -/
theorem standardPowerSum1995_eq (q : K) (hq : q ≠ 0) (L : Matrix (Fin N) (Fin N) A) (k : ℕ) :
    algebraMap K A (q ^ (1 - (N : ℤ))) * standardTrace1995 q (L ^ k) =
      algebraMap K A q * standardTrace1997 q (L ^ k) := by
  rw [standardTrace1997_eq q hq, ← mul_assoc, ← map_mul, zpow_sub₀ hq, zpow_one,
    zpow_natCast, div_eq_mul_inv]

private theorem firstPair_standardR (q : K) :
    Trace.firstPair (standardR (ι := Fin N) q) = standardR12 q := by
  rw [standardR12_eq_kronecker]
  ext ⟨a, b, c⟩ ⟨i, j, k⟩
  by_cases h : c = k <;>
    simp [Trace.firstPair, Trace.liftFirst, Matrix.reindex_apply, Matrix.submatrix_apply, h]

private theorem lastPair_standardR (q : K) :
    Trace.lastPair (standardR (ι := Fin N) q) = standardR23 q := by
  rw [standardR23_eq_kronecker]
  ext ⟨a, b, c⟩ ⟨i, j, k⟩
  by_cases h : a = i <;>
    simp [Trace.lastPair, h]

/-- The standard braid relation in the pair placements used by the trace. -/
theorem standardR_yang_baxter_trace (q : K) (hq : q ≠ 0) :
    Trace.firstPair (standardR (ι := Fin N) q) * Trace.lastPair (standardR q) *
        Trace.firstPair (standardR q) =
      Trace.lastPair (standardR q) * Trace.firstPair (standardR q) * Trace.lastPair (standardR q) := by
  simpa only [firstPair_standardR, lastPair_standardR] using
    (standardR_yang_baxter (ι := Fin N) q hq)

/-- The closedness-normalized trace of each power commutes with the entries
of a matrix satisfying the standard reflection equation. -/
theorem standardTrace1997_power_commutes (q : K) (hq : q ≠ 0)
    (L : Matrix (Fin N) (Fin N) A)
    (hre : Trace.mapScalar (standardR q) * Trace.liftFirst L *
        Trace.mapScalar (standardR q) * Trace.liftFirst L =
      Trace.liftFirst L * Trace.mapScalar (standardR q) *
        Trace.liftFirst L * Trace.mapScalar (standardR q))
    (k : ℕ) (a b : Fin N) :
    standardTrace1997 q (L ^ k) * L a b = L a b * standardTrace1997 q (L ^ k) := by
  let R : Matrix (Fin N × Fin N) (Fin N × Fin N) K := standardR q
  let S := R - (q - q⁻¹) • 1
  let W : Matrix (Fin N × Fin N) (Fin N × Fin N) K := standardRPartialTranspose q
  have detW := (Matrix.isUnit_iff_isUnit_det _).mp (standardR_closed (ι := Fin N) q hq)
  have hRS : R * S = 1 := by
    change R * (R - (q - q⁻¹) • 1) = 1
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, show R * R = _ from standardR_hecke q hq,
      add_sub_cancel_right]
  have hSR : S * R = 1 := by
    change (R - (q - q⁻¹) • 1) * R = 1
    rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, show R * R = _ from standardR_hecke q hq,
      add_sub_cancel_right]
  exact Trace.weights_from_closed_commute_of_hecke L R S W⁻¹ (q - q⁻¹) hRS hSR
    (Matrix.nonsing_inv_mul _ detW) (Matrix.mul_nonsing_inv _ detW)
    (standardR_yang_baxter_trace q hq) rfl hre k a b

/-- Centrality of the explicit standard quantum traces of powers from 1995. -/
theorem standardTrace1995_power_commutes (q : K) (hq : q ≠ 0)
    (L : Matrix (Fin N) (Fin N) A)
    (hre : Trace.mapScalar (standardR q) * Trace.liftFirst L *
        Trace.mapScalar (standardR q) * Trace.liftFirst L =
      Trace.liftFirst L * Trace.mapScalar (standardR q) *
        Trace.liftFirst L * Trace.mapScalar (standardR q))
    (k : ℕ) (a b : Fin N) :
    standardTrace1995 q (L ^ k) * L a b = L a b * standardTrace1995 q (L ^ k) := by
  have hmul : algebraMap K A (q ^ N) * standardTrace1997 q (L ^ k) = standardTrace1995 q (L ^ k) := by
    rw [standardTrace1997_eq q hq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hq),
      map_one, one_mul]
  rw [← hmul]
  calc
    _ = algebraMap K A (q ^ N) * (standardTrace1997 q (L ^ k) * L a b) := mul_assoc _ _ _
    _ = algebraMap K A (q ^ N) * (L a b * standardTrace1997 q (L ^ k)) := by
      rw [standardTrace1997_power_commutes q hq L hre]
    _ = (algebraMap K A (q ^ N) * L a b) * standardTrace1997 q (L ^ k) := (mul_assoc _ _ _).symm
    _ = _ := by rw [Algebra.commutes, mul_assoc]

/-- The 1997 trace of a standard generator-matrix power belongs to the center
of the universal reflection equation algebra. -/
theorem standardTrace1997_mem_center (q : K) (hq : q ≠ 0) (k : ℕ) :
    standardTrace1997 q (Reflection.generators (standardR (ι := Fin N) q) ^ k) ∈
      Subalgebra.center K (Reflection.Algebra (standardR (ι := Fin N) q)) := by
  refine Subalgebra.mem_center_iff.mpr fun w =>
    (Trace.commute_all_of_commute_generators (standardR q) ?_ w).symm
  exact standardTrace1997_power_commutes q hq _ (Reflection.generators_satisfy (standardR q)) k

/-- The normalized elements of (2.6) of Pyatov–Saponov (1995) belong to the center
of the standard universal reflection equation algebra. -/
theorem standardPowerSum1995_mem_center (q : K) (hq : q ≠ 0) (k : ℕ) :
    algebraMap K (Reflection.Algebra (standardR (ι := Fin N) q)) (q ^ (1 - (N : ℤ))) *
      standardTrace1995 q (Reflection.generators (standardR q) ^ k) ∈
      Subalgebra.center K (Reflection.Algebra (standardR (ι := Fin N) q)) := by
  rw [standardPowerSum1995_eq q hq]
  exact (Subalgebra.center K _).mul_mem ((Subalgebra.center K _).algebraMap_mem q)
    (standardTrace1997_mem_center q hq k)

end QuantumCharacteristicIdentities
