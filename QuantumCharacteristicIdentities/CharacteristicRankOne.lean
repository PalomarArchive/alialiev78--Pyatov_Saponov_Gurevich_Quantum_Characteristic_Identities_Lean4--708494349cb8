module

public import QuantumCharacteristicIdentities.CommonCharacteristic
public import QuantumCharacteristicIdentities.EvenRankNewton

/-! # Characteristic identity from a rank-one tensor projector -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K A I J : Type*} [Field K] [Ring A] [Algebra K A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Place the same top operator on the last tensor block using the given
identification of its index sets. -/
def shiftedTopOperator (e : (J × I) ≃ (I × J)) (P : Matrix (I × J) (I × J) K) :
    Matrix ((I × J) × I) ((I × J) × I) K :=
  fun a b => if a.1.1 = b.1.1 then P (e (a.1.2, a.2)) (e (b.1.2, b.2)) else 0

omit [Fintype J] [DecidableEq J] in
theorem shiftedTopOperator_eq_cap_product (e : (J × I) ≃ (I × J)) (u v : I × J → K) :
    shiftedTopOperator e (Trace.scalarColumn u * Trace.scalarRow v : Matrix _ _ K) =
      (Trace.shiftedColumn (u ∘ e) * Trace.shiftedRow (v ∘ e) : Matrix ((I × J) × I) ((I × J) × I) K) := by
  ext ⟨⟨a, x⟩, b⟩ ⟨⟨c, y⟩, d⟩
  by_cases h : a = c
  · subst c
    simp [shiftedTopOperator, Trace.scalarColumn, Trace.scalarRow, Trace.shiftedColumn,
      Trace.shiftedRow, Matrix.mul_apply, ite_mul, mul_ite]
  · simp [shiftedTopOperator, Trace.shiftedColumn, Trace.shiftedRow, Matrix.mul_apply,
      ite_mul, mul_ite, h]

/-- The quantum characteristic formula follows from top rank one and
next-projector vanishing, with both tensor placements expressed as
matrices. The normalized caps used to define the coefficients are
constructed from the rank-one projector. -/
theorem cayleyHamilton_of_rankOne_projector {n : ℕ} (q : K) (hq : q ≠ 0)
    (s : Hecke.System K (Matrix (I × J) (I × J) A) (q ^ 2) n) (L : Matrix I I A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) (Trace.liftFirst L))
    (hre : let M : Matrix (I × J) (I × J) A := Trace.liftFirst L
      s.T 0 * M * s.T 0 * M = M * s.T 0 * M * s.T 0)
    (hw : ∀ j, 0 < j → j ≤ n + 2 → newtonWeight q j ≠ 0)
    (P : Matrix (I × J) (I × J) K) (hP : P * P = P)
    (hrank : Module.finrank K (LinearMap.range P.mulVecLin) = 1)
    (hPs : Trace.mapScalar P = Hecke.antisymmetrizer s.T (q ^ 2) (n + 1))
    (t : Hecke.System K (Matrix ((I × J) × I) ((I × J) × I) K) (q ^ 2) (n + 1))
    (hnext : Hecke.antisymmetrizer t.T (q ^ 2) (n + 2) = 0)
    (hPt : Hecke.antisymmetrizer t.T (q ^ 2) (n + 1) = Trace.liftFirst P)
    (e : (J × I) ≃ (I × J))
    (hQt : Hecke.antisymmetrizer (t.shift 1).T (q ^ 2) (n + 1) = shiftedTopOperator e P) :
    ∃ u v : I × J → K, (∑ x, v x * u x = 1) ∧
      (Trace.scalarColumn u * Trace.scalarRow v : Matrix _ _ K) = P ∧
      (let σ := contractedCharacteristicCoefficient q s (Trace.liftFirst L)
        (Trace.scalarColumn u) (Trace.scalarRow v)
       (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar I (σ (n + 1 - i))) = 0) := by
  obtain ⟨u, v, hvu, huv⟩ := matrixRankOne_normalized_caps P hP hrank
  refine ⟨u, v, hvu, huv, ?_⟩
  exact cayleyHamilton_of_vanishing_next q hq s L hL hre hw u v hvu
    (by rw [normalizedCaps_map, huv, hPs]) (u ∘ e) (v ∘ e) t hnext
    (by rw [hPt, ← huv, liftFirst_eq_unshifted_cap_product])
    (by rw [hQt, ← huv, shiftedTopOperator_eq_cap_product])

omit [Fintype J] [DecidableEq J] in
/-- The characteristic identity for the top projector of a closed even
Hecke symmetry, with the tensor placements in product coordinates. -/
theorem tensorCayleyHamilton_of_vanishing {q : K} (hq : q ≠ 0) (p : ℕ)
    (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (s : Hecke.System K (Matrix (I × (Fin p → I)) (I × (Fin p → I)) A) (q ^ 2) p)
    (t : Hecke.System K (Matrix ((I × (Fin p → I)) × I) ((I × (Fin p → I)) × I) K)
      (q ^ 2) (p + 1))
    (hL : ∀ i, 0 < i → i < p → Commute (s.T i) (Trace.liftFirst L))
    (hre : let M : Matrix (I × (Fin p → I)) (I × (Fin p → I)) A := Trace.liftFirst L
      s.T 0 * M * s.T 0 * M = M * s.T 0 * M * s.T 0)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hne : tensorProjector R q (p + 1) ≠ 0) (hnextCanonical : tensorProjector R q (p + 2) = 0)
    (hw : ∀ j, 0 < j → j ≤ p + 2 → newtonWeight q j ≠ 0)
    (hPs : Trace.mapScalar (tensorTopProjector R q p) = Hecke.antisymmetrizer s.T (q ^ 2) (p + 1))
    (hnext : Hecke.antisymmetrizer t.T (q ^ 2) (p + 2) = 0)
    (hPt : Hecke.antisymmetrizer t.T (q ^ 2) (p + 1) = Trace.liftFirst (tensorTopProjector R q p))
    (e : ((Fin p → I) × I) ≃ (I × (Fin p → I)))
    (hQt : Hecke.antisymmetrizer (t.shift 1).T (q ^ 2) (p + 1) =
      shiftedTopOperator e (tensorTopProjector R q p)) :
    ∃ u v : I × (Fin p → I) → K, (∑ x, v x * u x = 1) ∧
      (Trace.scalarColumn u * Trace.scalarRow v : Matrix _ _ K) = tensorTopProjector R q p ∧
      (let σ := contractedCharacteristicCoefficient q s (Trace.liftFirst L)
        (Trace.scalarColumn u) (Trace.scalarRow v)
       (∑ i ∈ Finset.range (p + 2), (-L) ^ i * Matrix.scalar I (σ (p + 1 - i))) = 0) := by
  obtain ⟨hidem, hrank⟩ := tensorTopProjector_idempotent_rankOne hq p R hquad hbraid hclosed
    hne hnextCanonical hw
  exact cayleyHamilton_of_rankOne_projector q hq s L hL hre hw (tensorTopProjector R q p)
    hidem hrank hPs t hnext hPt e hQt

end QuantumCharacteristicIdentities
