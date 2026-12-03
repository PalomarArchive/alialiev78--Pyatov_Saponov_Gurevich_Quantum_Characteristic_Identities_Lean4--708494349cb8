module

public import QuantumCharacteristicIdentities.GenericEvenWeights
public import QuantumCharacteristicIdentities.GenericMatrixLegs

/-! # The two Levi-Civita contractions of the canonical symmetrizer -/

@[expose] public section

namespace QuantumCharacteristicIdentities.ClosedEvenHecke

open Matrix
open scoped BigOperators

variable {K I A : Type*} [Field K] [Fintype I] [DecidableEq I] [Ring A] [Algebra K A]
variable {R inv : Matrix (I × I) (I × I) K} {q : K} {p : ℕ}

/-- The canonical symmetrizer in (2.25) commutes with each adjacent braid. -/
theorem symmetrizer_commutes (h : ClosedEvenHecke R inv q p) (X : Matrix I I A)
    {j : ℕ} (hj : j + 1 < p + 1) :
    let r (i : ℕ) := genericMatrixWord R p X (i + 1)
    Commute (Hecke.symmetrize r (Trace.liftFirst X) (p + 1)) (r j) :=
  Hecke.symmetrize_commutes (fun i => genericMatrixWord R p X (i + 1)) (Trace.liftFirst X)
    (q - q⁻¹) (p + 1) j hj (genericMatrixWord_quad q R p X h.hecke (j + 1) (by omega) hj)
    (fun i hi => genericMatrixWord_braid R p X h.braid (i + 1) (by omega) hi)
    (fun i j hj hij => genericMatrixWord_distant R p X (i + 1) (j + 1) (by omega) hj)
    (fun i hi _ => genericMatrixWord_distant R p X 0 (i + 1) (by omega) hi)

/-- The two contractions in (2.26) hold for every coefficient matrix, with
the same normalized pair for both contractions and the closedness weight C. -/
theorem symmetrizer_contractions (h : ClosedEvenHecke R inv q p) :
    let D := I × (Fin p → I)
    ∃ u v : D → K, (∑ a, v a * u a) = 1 ∧
      (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D K) = tensorTopProjector R q p ∧
      ∀ X : Matrix I I A,
        let S := Hecke.symmetrize (fun i => genericMatrixWord R p X (i + 1)) (Trace.liftFirst X) (p + 1)
        let t := algebraMap K A q * Trace.weighted (Trace.weightOfInverse inv) X
        (∀ b, (Trace.scalarRow v * S : Matrix Unit D A) () b = t * algebraMap K A (v b)) ∧
          (∀ a, (S * Trace.scalarColumn u : Matrix D Unit A) a () = algebraMap K A (u a) * t) := by
  let D := I × (Fin p → I)
  let e := Fin.consEquiv (fun _ : Fin (p + 1) => I)
  obtain ⟨u₀, v₀, hu₀v₀, hfactor, _, _, hC, _⟩ := h.leviCivita_weight_formulas
  let u := u₀ ∘ e
  let v := v₀ ∘ e
  have huv : (∑ a, v a * u a) = 1 := (e.sum_comp (fun a => v₀ a * u₀ a)).trans hu₀v₀
  have hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D K) = tensorTopProjector R q p := by
    change Trace.scalarColumn u * Trace.scalarRow v =
      Matrix.reindex e.symm e.symm (tensorProjector R q (p + 1))
    rw [hfactor]
    ext a b
    simp [Trace.scalarColumn, Trace.scalarRow, Matrix.mul_apply, Matrix.vecMulVec_apply, u, v]
  refine ⟨u, v, huv, hP, fun X => ?_⟩
  let r (i : ℕ) := genericMatrixWord R p X (i + 1)
  let s := genericMatrixSystem q h.parameter_ne_zero R p X h.hecke h.braid
  let P : Matrix D D A := Trace.scalarColumn u * Trace.scalarRow v
  let S := Hecke.symmetrize r (Trace.liftFirst X) (p + 1)
  have hPs : P = Hecke.antisymmetrizer s.T (q ^ 2) (p + 1) := by
    dsimp only [P]
    rw [normalizedCaps_map, hP]
    exact genericMatrixSystem_top_eq q h.parameter_ne_zero R p X h.hecke h.braid
  have he (i : ℕ) (hi : i + 1 < p + 1) : r i * P = (-q⁻¹) • P ∧ P * r i = (-q⁻¹) • P := by
    have hp := s.paper_eigen q le_rfl hi (fun _ hk => h.geometric_ne_zero (by omega))
    dsimp only at hp
    rw [← hPs, genericMatrixSystem_originalGenerator] at hp
    exact hp
  have hcomm : Commute S P := by
    rw [hPs]
    apply Hecke.commute_antisymmetrizer
    intro j hj
    rw [genericMatrixSystem_T]
    exact (h.symmetrizer_commutes X hj).smul_right (-q)
  have hs := Trace.symmetrize_tensor_contractions q h.parameter_ne_zero (p + 1) (by omega)
    r u v X huv (fun i hi => (he i hi).2) (fun i hi => (he i hi).1) hcomm
  rw [hC]
  exact hs

end QuantumCharacteristicIdentities.ClosedEvenHecke
