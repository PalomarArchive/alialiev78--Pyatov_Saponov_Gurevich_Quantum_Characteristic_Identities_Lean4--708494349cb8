module

public import QuantumCharacteristicIdentities.EvenRankLocal

/-!
# Top tensors of general even closed Hecke symmetries

Vanishing in the next tensor degree forces the nonzero top projector to
factor as the normalized pair used in the reflection-equation identities.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- A rank-one matrix idempotent is a normalized outer product. -/
theorem matrix_rankOne_factorization {D : Type*} [Fintype D] [DecidableEq D]
    (P : Matrix D D K) (hP : P * P = P)
    (hrank : Module.finrank K (LinearMap.range P.mulVecLin) = 1) :
    ∃ u v : D → K, v ⬝ᵥ u = 1 ∧ P = vecMulVec u v := by
  have hs := matrix_idempotent_split P hP
  dsimp only at hs
  rw [hrank] at hs
  obtain ⟨F, G, hGF, hFG⟩ := hs
  let u (i : D) := F i 0
  let v (i : D) := G 0 i
  refine ⟨u, v, ?_, ?_⟩
  · have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) K => M 0 0) hGF
    simpa [Matrix.mul_apply, u, v, dotProduct] using h
  · ext a b
    rw [← hFG, Matrix.mul_apply, Fin.sum_univ_one, vecMulVec_apply]

/-- The antisymmetrizer is an idempotent in every tensor degree. -/
theorem tensorProjector_idempotent (R : Matrix (I × I) (I × I) K) (q : K) (hq : q ≠ 0)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (n : ℕ) (hn : ∀ k < n, Hecke.geometric (q ^ 2) (k + 1) ≠ 0) :
    tensorProjector R q n * tensorProjector R q n = tensorProjector R q n :=
  (tensorHeckeSystem q hq R n hquad hbraid).idempotent (by omega) hn

/-- The top projector of a closed even Hecke symmetry has paired
Levi-Civita tensors, normalized as in (2.21), with the two sign
eigenrelations of (2.22). -/
theorem tensorProjector_top_tensors (R : Matrix (I × I) (I × I) K) (q : K) (hq : q ≠ 0)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R)) (p : ℕ) (hp : 0 < p)
    (hn : ∀ k < p + 1, Hecke.geometric (q ^ 2) (k + 1) ≠ 0)
    (hne : tensorProjector R q p ≠ 0) (hnext : tensorProjector R q (p + 1) = 0) :
    ∃ u v : (Fin p → I) → K, v ⬝ᵥ u = 1 ∧ tensorProjector R q p = vecMulVec u v ∧
      (∀ i, i + 1 < p → tensorAdjacent R p i *ᵥ u = (-q⁻¹) • u) ∧
      (∀ i, i + 1 < p → v ᵥ* tensorAdjacent R p i = (-q⁻¹) • v) := by
  let P := tensorProjector R q p
  let s := tensorHeckeSystem q hq R p hquad hbraid
  have hpn : ∀ k < p, Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := fun k hk => hn k (by omega)
  have hrank := tensorProjector_rank_one R q hq hquad hbraid hclosed p hp hn hne hnext
  obtain ⟨u, v, hpair, hP⟩ := matrix_rankOne_factorization P
    (tensorProjector_idempotent R q hq hquad hbraid p hpn) hrank
  have hu : P *ᵥ u = u := by
    rw [hP, vecMulVec_mulVec, hpair, MulOpposite.op_one, one_smul]
  have hv : v ᵥ* P = v := by
    rw [hP, vecMul_vecMulVec, hpair, one_smul]
  have hgen (i : ℕ) : s.originalGenerator q i = tensorAdjacent R p i := by
    unfold s tensorHeckeSystem
    rw [Hecke.System.ofBraid_originalGenerator]
  have he (i : ℕ) (hi : i + 1 < p) :
      tensorAdjacent R p i * P = (-q⁻¹) • P ∧ P * tensorAdjacent R p i = (-q⁻¹) • P := by
    have h := s.paper_eigen q (n := p) (i := i) (by omega) hi hpn
    dsimp only at h
    rw [hgen] at h
    exact h
  refine ⟨u, v, hpair, hP, ?_, ?_⟩
  · intro i hi
    calc
      _ = (tensorAdjacent R p i * P) *ᵥ u := by rw [← Matrix.mulVec_mulVec, hu]
      _ = _ := by rw [(he i hi).1, Matrix.smul_mulVec, hu]
  · intro i hi
    calc
      _ = v ᵥ* (P * tensorAdjacent R p i) := by rw [← Matrix.vecMul_vecMul, hv]
      _ = _ := by rw [(he i hi).2, Matrix.vecMul_smul, hv]

end QuantumCharacteristicIdentities
