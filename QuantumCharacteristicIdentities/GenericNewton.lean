module

public import QuantumCharacteristicIdentities.CanonicalTensorSystem
public import QuantumCharacteristicIdentities.GenericMatrixLegs
public import QuantumCharacteristicIdentities.GenericParameter
public import QuantumCharacteristicIdentities.CanonicalMinors
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Quantum Newton identities for an arbitrary closed even Hecke matrix -/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K I A : Type*} [Field K] [Fintype I] [DecidableEq I] [Ring A] [Algebra K A]

/-- Equation (3.3) for a closed even Hecke matrix with top degree `p + 1`.
The braid words, contractions and projectors use the canonical tensor
realizations. The matrix `inv` is the inverse partial transpose from (2.9). -/
theorem genericQuantumNewton {q : K} (hq : q ≠ 0) (p : ℕ)
    (R inv : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (hInv : inv * Trace.firstTransposeUnbraided R = 1)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hL : Reflection.Satisfies R L)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0)
    (hweight : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hip : i ≤ p + 1) :
    QuantumNewton q (fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k))
      (canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)) i := by
  obtain ⟨u, v, _, huv, hN⟩ := tensorQuantumNewton_of_vanishing hq p R inv L
    (genericMatrixWord R p L) (newtonTensorSystem q hq R p hquad hbraid)
    hInv hquad hbraid hne hnext (genericMatrixWord_zero R p L)
    (genericMatrixWord_quad q R p L hquad) (genericMatrixWord_braid R p L hbraid)
    (genericMatrixWord_distant R p L) (genericMatrixWord_reflection R p L hL)
    (genericMatrixWord_top_eq q R p L) (newtonTensorSystem_first q hq R p hquad hbraid)
    (newtonTensorSystem_shift q hq R p hquad hbraid)
    (newtonTensorSystem_next q hq R p hquad hbraid hnext) hweight
  rw [canonicalMatrixMinor_eq q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p) u v huv]
  exact hN i hi hip

/-- The quantum Newton identities in the closedness and non-root-of-unity
conventions of the paper. -/
theorem genericQuantumNewton_of_not_root_of_unity {q : K} (hq : q ≠ 0) (p : ℕ)
    (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hL : Reflection.Satisfies R L)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0)
    {i : ℕ} (hi : 0 < i) (hip : i ≤ p + 1) :
    QuantumNewton q (fun k => q • Trace.weighted
      (Trace.weightOfInverse (Trace.firstTransposeUnbraided R)⁻¹) (L ^ k))
      (canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)) i := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hclosed
  exact genericQuantumNewton hq p R (Trace.firstTransposeUnbraided R)⁻¹ L
    (Matrix.nonsing_inv_mul _ hd) hquad hbraid hL hne hnext
    (fun _ hk _ => newtonWeight_ne_zero_of_not_root_of_unity q hq horder hk) hi hip

/-- The canonical minors in degrees through the Hecke rank are central in
its universal reflection equation algebra. -/
theorem genericEvenMinors_mem_center {q : K} (hq : q ≠ 0) (p : ℕ)
    (R inv : Matrix (I × I) (I × I) K)
    (hInv : inv * Trace.firstTransposeUnbraided R = 1)
    (hInv' : Trace.firstTransposeUnbraided R * inv = 1)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0)
    (hweight : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0)
    {i : ℕ} (hip : i ≤ p + 1) :
    canonicalMatrixMinor q (p + 1) (genericMatrixWord R p (Reflection.generators R))
      (tensorTopProjector R q p) i ∈ Subalgebra.center K (Reflection.Algebra R) := by
  let L := Reflection.generators R
  let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
  let s := fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k)
  have hσ : σ 0 = 1 := rfl
  have hN (k : ℕ) (hk : 0 < k) (hkp : k ≤ p + 1) : QuantumNewton q s σ k :=
    genericQuantumNewton hq p R inv L hInv hquad hbraid (Reflection.generators_satisfy R)
      hne hnext hweight hk hkp
  have hc (k : ℕ) : s k ∈ Subalgebra.center K (Reflection.Algebra R) :=
    (Subalgebra.center K (Reflection.Algebra R)).smul_mem
      (Trace.weighted_power_central_of_hecke R inv (q - q⁻¹) hquad hInv hInv' hbraid k) q
  exact minors_mem_center_of_newton hσ (fun k hk hkp => hweight k hk (by omega)) hN
    (fun k _ _ => hc k) i hip

end QuantumCharacteristicIdentities
