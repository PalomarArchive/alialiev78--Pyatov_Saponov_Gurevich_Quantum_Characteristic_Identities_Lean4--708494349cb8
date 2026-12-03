module

public import QuantumCharacteristicIdentities.EvenRankLocal
public import QuantumCharacteristicIdentities.MatrixNewton
public import QuantumCharacteristicIdentities.RankOneCaps
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Closed even-rank Newton identities with derived alternating tensors -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K I A : Type*} [Field K] [Fintype I] [DecidableEq I] [Ring A] [Algebra K A]

/-- The even-rank top projector with the first tensor index separated. -/
noncomputable def tensorTopProjector (R : Matrix (I × I) (I × I) K) (q : K) (p : ℕ) :
    Matrix (I × (Fin p → I)) (I × (Fin p → I)) K :=
  Matrix.reindexAlgEquiv K K (Fin.consEquiv (fun _ : Fin (p + 1) => I)).symm
    (tensorProjector R q (p + 1))

/-- In the separated tensor coordinates, the top projector is a rank-one idempotent. -/
theorem tensorTopProjector_idempotent_rankOne {q : K} (hq : q ≠ 0) (p : ℕ)
    (R : Matrix (I × I) (I × I) K)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnextCanonical : tensorProjector R q (p + 2) = 0)
    (hweight : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0) :
    let P := tensorTopProjector R q p
    P * P = P ∧ Module.finrank K (LinearMap.range P.mulVecLin) = 1 := by
  let P := tensorProjector R q (p + 1)
  let e := (Fin.consEquiv (fun _ : Fin (p + 1) => I)).symm
  let f := Matrix.reindexAlgEquiv K K e
  have hgeom (k : ℕ) (hk : k < p + 2) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [show Hecke.geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k
      from (qInteger_succ_mul_pow q hq k).symm, qInteger]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega)))
      (pow_ne_zero _ hq)
  have hrank : P.rank = 1 := tensorProjector_rank_one R q hq hquad hbraid hclosed (p + 1) (by omega)
    hgeom hne hnextCanonical
  have hid : P * P = P := (tensorHeckeSystem q hq R (p + 1) hquad hbraid).idempotent
    (n := p + 1) (by omega) (fun k hk => hgeom k (by omega))
  constructor
  · change f P * f P = f P
    rw [← map_mul, hid]
  · change (P.reindex e e).rank = 1
    rw [Matrix.rank_reindex, hrank]

/-- The rank-one result for the closed Hecke braiding supplies normalized
alternating tensors for the Newton relations. The two placement equalities
identify the top projector in the coefficient and larger tensor spaces. -/
theorem tensorQuantumNewton_of_vanishing {q : K} (hq : q ≠ 0) (p : ℕ)
    (R inv : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (r : ℕ → Matrix (I × (Fin p → I)) (I × (Fin p → I)) A)
    (s : Hecke.System K (Matrix (Trace.TripleIndex I (Fin p → I))
      (Trace.TripleIndex I (Fin p → I)) K) (q ^ 2) (p + 1))
    (hInv : inv * Trace.firstTransposeUnbraided R = 1)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnextCanonical : tensorProjector R q (p + 2) = 0)
    (hL : r 0 = Trace.liftFirst L)
    (hquadR : ∀ k, 0 < k → k < p + 1 → r k * r k = 1 + (q - q⁻¹) • r k)
    (hbraidR : ∀ k, 0 < k → k + 1 < p + 1 → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (hfar : ∀ k l, k + 1 < l → l < p + 1 → Commute (r k) (r l))
    (hre : 1 < p + 1 → r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (hP : Trace.mapScalar (tensorTopProjector R q p) =
      Hecke.antisymmetrizer (fun k => (-q : K) • r (k + 1)) (q ^ 2) (p + 1))
    (hfirst : s.originalGenerator q 0 = Trace.firstTwo R)
    (hshift : Hecke.antisymmetrizer (s.shift 1).T (q ^ 2) (p + 1) =
      liftLast (I := I) (tensorTopProjector R q p))
    (hnext : Hecke.antisymmetrizer s.T (q ^ 2) (p + 2) = 0)
    (hweight : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0) :
    ∃ u v : I × (Fin p → I) → K, (∑ a, v a * u a = 1) ∧
      (Trace.scalarColumn u * Trace.scalarRow v : Matrix _ _ K) = tensorTopProjector R q p ∧
      ∀ i, 0 < i → i ≤ p + 1 →
        QuantumNewton q (fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k))
          (matrixMinor q (p + 1) r u v) i := by
  have hclosed : IsUnit (Trace.firstTransposeUnbraided R) := isUnit_iff_exists_inv'.mpr ⟨inv, hInv⟩
  have ⟨hPtop, hRankTop⟩ := tensorTopProjector_idempotent_rankOne hq p R hquad hbraid hclosed
    hne hnextCanonical hweight
  obtain ⟨u, v, hpair, huv⟩ := matrixRankOne_normalized_caps _ hPtop hRankTop
  refine ⟨u, v, hpair, huv, fun i hi hip => ?_⟩
  refine matrixQuantumNewton_closed_of_vanishing hq p R inv L r u v s hInv hL hpair
    hquadR hbraidR hfar hre ?_ hfirst ?_ hnext hweight hi hip
  · rw [normalizedCaps_map, huv]
    exact hP
  · rw [hshift, ← huv, liftLast_eq_cap_product]

end QuantumCharacteristicIdentities
