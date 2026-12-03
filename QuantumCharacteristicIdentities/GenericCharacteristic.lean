module

public import QuantumCharacteristicIdentities.CanonicalMinors
public import QuantumCharacteristicIdentities.CanonicalTensorSystem
public import QuantumCharacteristicIdentities.GenericMatrixLegs
public import QuantumCharacteristicIdentities.GenericParameter

/-! # Cayley–Hamilton for an ordinary closed even Hecke symmetry -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I] [DecidableEq I]

/-- The quantum characteristic identity of a closed even Hecke symmetry
with the minors defined by the canonical top antisymmetrizer. -/
theorem genericCayleyHamilton {q : K} (hq : q ≠ 0) (p : ℕ)
    (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hre : Reflection.Satisfies R L)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0)
    (hw : ∀ j, 0 < j → j ≤ p + 2 → newtonWeight q j ≠ 0) :
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    (∑ i ∈ Finset.range (p + 2), (-L) ^ i * Matrix.scalar I (σ (p + 1 - i))) = 0 := by
  let r := genericMatrixWord R p L
  let s := genericMatrixSystem q hq R p L hquad hbraid
  let e := characteristicTripleEquiv (I := I) p
  let t := reindexedTensorHeckeSystem q hq R (p + 2) e hquad hbraid
  have htNext : Hecke.antisymmetrizer t.T (q ^ 2) (p + 2) = 0 := by
    rw [reindexedTensorHeckeSystem_topProjector, hnext]
    exact map_zero (Matrix.reindexAlgEquiv K K e.symm)
  have htTop : Hecke.antisymmetrizer t.T (q ^ 2) (p + 1) =
      Trace.liftFirst (tensorTopProjector R q p) := by
    have h := (reindexedTensorHeckeSystem_blockProjector q hq R (p + 2) e hquad hbraid 0 (p + 1)).trans
      (unshiftedTensorProjector_characteristicTriple R q p)
    simpa only [t, Hecke.System.shift, Nat.zero_add, tensorTopProjector, Matrix.coe_reindexAlgEquiv]
      using h
  have htShift : Hecke.antisymmetrizer (t.shift 1).T (q ^ 2) (p + 1) =
      shiftedTopOperator (shiftedTopIndexEquiv p) (tensorTopProjector R q p) := by
    rw [reindexedTensorHeckeSystem_blockProjector]
    exact shiftedTensorProjector_characteristicTriple R q p
  obtain ⟨u, v, hvu, hP, hh⟩ :=
    tensorCayleyHamilton_of_vanishing hq p R L s t
      (genericMatrixSystem_commute_first q hq R p L hquad hbraid)
      (genericMatrixSystem_reflection q hq R p L hquad hbraid hre)
      hquad hbraid hclosed hne hnext hw
      (genericMatrixSystem_top_eq q hq R p L hquad hbraid)
      htNext htTop (shiftedTopIndexEquiv p) htShift
  have hr (i : ℕ) : r (i + 1) = s.originalGenerator q i :=
    (genericMatrixSystem_originalGenerator q hq R p L hquad hbraid i).symm
  have hσ := contractedCharacteristicCoefficient_eq_matrixMinor q s (Trace.liftFirst L)
    r (genericMatrixWord_zero R p L) hr u v hvu (fun i hi h => hw i hi (by omega))
  rw [← canonicalMatrixMinor_eq q (p + 1) r _ u v hP] at hσ
  rw [hσ] at hh
  exact hh

/-- The characteristic relation on the generators of the universal
reflection equation algebra. -/
theorem genericUniversalCayleyHamilton {q : K} (hq : q ≠ 0) (p : ℕ)
    (R : Matrix (I × I) (I × I) K)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0)
    (hw : ∀ j, 0 < j → j ≤ p + 2 → newtonWeight q j ≠ 0) :
    let L := Reflection.generators R
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    (∑ i ∈ Finset.range (p + 2), (-L) ^ i * Matrix.scalar I (σ (p + 1 - i))) = 0 :=
  genericCayleyHamilton hq p R _ hquad hbraid hclosed (Reflection.generators_satisfy R) hne hnext hw

/-- The parameter condition in the article is sufficient for all the
normalizers in the characteristic identity. -/
theorem genericCayleyHamilton_of_not_root_of_unity {q : K} (hq : q ≠ 0)
    (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (p : ℕ)
    (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hre : Reflection.Satisfies R L)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0) :
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    (∑ i ∈ Finset.range (p + 2), (-L) ^ i * Matrix.scalar I (σ (p + 1 - i))) = 0 :=
  genericCayleyHamilton hq p R L hquad hbraid hclosed hre hne hnext
    (fun _ hi _ => newtonWeight_ne_zero_of_not_root_of_unity q hq horder hi)

end QuantumCharacteristicIdentities
