module

public import QuantumCharacteristicIdentities.CommonCharacteristic
public import QuantumCharacteristicIdentities.StandardMatrixLegs
public import QuantumCharacteristicIdentities.StandardNewton
public import QuantumCharacteristicIdentities.EpsilonOverlap

/-! # Standard quantum Cayley–Hamilton in arbitrary dimension -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The shifted covector in the product coordinates on the last tensor slots. -/
noncomputable def standardShiftedCovector (q : K) (n : ℕ)
    (t : (Fin n → Fin (n + 1)) × Fin (n + 1)) : K :=
  tensorEpsilonCovector q (n + 1) (Fin.snoc t.1 t.2)

theorem standard_shiftedOverlap (q : K) (n : ℕ) :
    (Trace.shiftedRow (standardShiftedCovector q n) * Trace.unshiftedColumn
      (standardTopColumn q n) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) =
        (standardShiftedEpsilonOverlap q n).transpose := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Trace.shiftedRow, Trace.unshiftedColumn,
    ite_mul, mul_ite, Matrix.transpose_apply, standardShiftedEpsilonOverlap,
    standardShiftedCovector, standardTopColumn]

/-- The standard characteristic identity (2.17) of Pyatov–Saponov,
using exactly the same minors as the standard quantum Newton identity. -/
theorem standardCayleyHamilton1995 {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hre : Reflection.Satisfies (standardR q) L)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0) :
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) = 0 := by
  let r := standardMatrixWord q n L
  let s := standardMatrixSystem q hq n L
  have hu (i : ℕ) (hi : i ≤ n) : qInteger q (i + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (hw _ (by omega) (by omega))
  have hnorm := tensorEpsilonSquaredNorm_ne_zero q hq (n + 1) (fun i hi => hu i (by omega))
  have hvu := standardTop_pairing q n hnorm
  have hP := standardMatrixWord_top_eq q hq n L hdiag (fun i hi => hu i (by omega))
  have hov : IsUnit (Trace.shiftedRow (standardShiftedCovector q n) * Trace.unshiftedColumn
      (standardTopColumn q n) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) := by
    rw [standard_shiftedOverlap]
    have h := standardShiftedEpsilonOverlap_isUnit q hq n hu
    rw [standardShiftedEpsilonOverlap_eq_smul_one q hq n hu] at h ⊢
    simpa only [Matrix.transpose_smul, Matrix.transpose_one] using h
  have hL := standardMatrixSystem_commute_first q hq n L
  have hreflection := standardMatrixSystem_reflection q hq n L hre
  have hh := cayleyHamilton_of_tensorSystem q hq s L hL hreflection hw
    (standardTopColumn q n) (standardTopCovector q n) hvu hP (standardShiftedCovector q n) hov
  have hr (i : ℕ) : r (i + 1) = s.originalGenerator q i := by
    change r (i + 1) = (-q)⁻¹ • (standardMatrixSystem q hq n L).T i
    rw [standardMatrixSystem_T, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul]
  rw [contractedCharacteristicCoefficient_eq_matrixMinor q s (Trace.liftFirst L) r rfl hr _ _ hvu hw] at hh
  simpa only [standardMinor1995_eq] using hh

/-- The 1995 characteristic identity for the universal standard algebra. -/
theorem standardUniversalCayleyHamilton1995 {q : K} (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0) :
    let L := Reflection.generators (standardR (ι := Fin (n + 1)) q)
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) = 0 :=
  standardCayleyHamilton1995 hq n _ (Reflection.generators_satisfy _) hdiag hw

/-- The first `n + 1` minors generate all power sums of the standard algebra. -/
theorem standardAdjoin_all_eq {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (hre : Reflection.Satisfies (standardR q) L)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0) :
    Algebra.adjoin K (Set.range (standardPowerSum1995 q L)) =
      Algebra.adjoin K (degreeValues (standardMinor1995 q n (standardMatrixWord q n L)) (n + 1)) :=
  standardAdjoin_all_eq_of_cayleyHamilton hq n L hre hdiag hw
    (standardCayleyHamilton1995 hq n L hre hdiag hw)

/-- The 1995 and 1997 Newton identities and the characteristic identity
in the standard realization, with one common coefficient sequence. -/
theorem standardNewton_and_CayleyHamilton {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (hre : Reflection.Satisfies (standardR q) L)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0) :
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∀ i, 0 < i → i ≤ n + 1 → QuantumNewton q (standardPowerSum1995 q L) σ i) ∧
    (∀ i, 0 < i → i ≤ n + 1 → QuantumNewton q (fun k => q • standardTrace1997 q (L ^ k)) σ i) ∧
    (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) = 0 := by
  dsimp only
  refine ⟨fun _ hi hin => standardMatrixQuantumNewton1995 hq n L hre hdiag hw hi hin,
    ?_, standardCayleyHamilton1995 hq n L hre hdiag hw⟩
  rw [standardMinor1995_eq]
  exact fun _ hi hin => standardMatrixQuantumNewton1997 hq n L hre hdiag hw hi hin

end QuantumCharacteristicIdentities
