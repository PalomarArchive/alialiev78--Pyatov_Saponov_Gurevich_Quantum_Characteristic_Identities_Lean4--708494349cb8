module

public import QuantumCharacteristicIdentities.CanonicalTopPlacement

/-! # Canonical Hecke systems in product coordinates -/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K I D : Type*} [Field K] [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D]

/-- Transport the canonical adjacent Hecke generators to any equivalent tensor coordinates. -/
noncomputable def reindexedTensorHeckeSystem (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (n : ℕ) (e : D ≃ (Fin n → I))
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Hecke.System K (Matrix D D K) (q ^ 2) (n - 1) :=
  (tensorHeckeSystem q hq R n hquad hbraid).map
    (Matrix.reindexAlgEquiv K K e.symm).toAlgHom

/-- Undoing Hecke normalization recovers the unnormalized adjacent braid. -/
theorem reindexedTensorHeckeSystem_originalGenerator (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (n : ℕ) (e : D ≃ (Fin n → I))
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) (i : ℕ) :
    (reindexedTensorHeckeSystem q hq R n e hquad hbraid).originalGenerator q i =
      Matrix.reindex e.symm e.symm (tensorAdjacent R n i) := by
  let f := Matrix.reindexAlgEquiv K K e.symm
  change (-q)⁻¹ • f ((-q) • tensorAdjacent R n i) = f (tensorAdjacent R n i)
  rw [map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul]

/-- Reindexing commutes with the normalized recursion on a block of tensor legs. -/
theorem reindexedTensorHeckeSystem_blockProjector (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (n : ℕ) (e : D ≃ (Fin n → I))
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) (a m : ℕ) :
    Hecke.antisymmetrizer ((reindexedTensorHeckeSystem q hq R n e hquad hbraid).shift a).T
      (q ^ 2) m = Matrix.reindex e.symm e.symm
        (Hecke.blockProjector (fun i => (-q) • tensorAdjacent R n i) (q ^ 2) a m) :=
  (Hecke.antisymmetrizer_map (Matrix.reindexAlgEquiv K K e.symm).toAlgHom
    (fun i => (-q) • tensorAdjacent R n (a + i)) (q ^ 2) m).symm

/-- The full-degree projector of the transported system is the reindexed canonical one. -/
theorem reindexedTensorHeckeSystem_topProjector (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (n : ℕ) (e : D ≃ (Fin n → I))
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Hecke.antisymmetrizer (reindexedTensorHeckeSystem q hq R n e hquad hbraid).T
      (q ^ 2) n = Matrix.reindex e.symm e.symm (tensorProjector R q n) :=
  (Hecke.antisymmetrizer_map (Matrix.reindexAlgEquiv K K e.symm).toAlgHom
    (fun i => (-q) • tensorAdjacent R n i) (q ^ 2) n).symm

/-- The extended tensor system in the coordinates of the first-leg partial trace. -/
noncomputable def newtonTensorSystem (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (p : ℕ)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Hecke.System K (Matrix (Trace.TripleIndex I (Fin p → I))
      (Trace.TripleIndex I (Fin p → I)) K) (q ^ 2) (p + 1) :=
  reindexedTensorHeckeSystem q hq R (p + 2) (newtonTripleEquiv p) hquad hbraid

theorem newtonTensorSystem_first (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (p : ℕ)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    (newtonTensorSystem q hq R p hquad hbraid).originalGenerator q 0 = Trace.firstTwo R :=
  (reindexedTensorHeckeSystem_originalGenerator q hq R (p + 2) (newtonTripleEquiv p)
    hquad hbraid 0).trans (tensorAdjacent_first_newtonTriple R p)

theorem newtonTensorSystem_shift (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (p : ℕ)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R) :
    Hecke.antisymmetrizer ((newtonTensorSystem q hq R p hquad hbraid).shift 1).T
      (q ^ 2) (p + 1) = liftLast (I := I) (tensorTopProjector R q p) :=
  (reindexedTensorHeckeSystem_blockProjector q hq R (p + 2) (newtonTripleEquiv p)
    hquad hbraid 1 (p + 1)).trans (shiftedTensorProjector_newtonTriple R q p)

theorem newtonTensorSystem_next (q : K) (hq : q ≠ 0)
    (R : Matrix (I × I) (I × I) K) (p : ℕ)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hnext : tensorProjector R q (p + 2) = 0) :
    Hecke.antisymmetrizer (newtonTensorSystem q hq R p hquad hbraid).T (q ^ 2) (p + 2) = 0 := by
  unfold newtonTensorSystem
  rw [reindexedTensorHeckeSystem_topProjector, hnext]
  exact map_zero (Matrix.reindexAlgEquiv K K (newtonTripleEquiv (I := I) p).symm)

end QuantumCharacteristicIdentities
