module

public import QuantumCharacteristicIdentities.GenericAdjointCoaction
public import QuantumCharacteristicIdentities.GenericCharacteristic
public import QuantumCharacteristicIdentities.GenericNewton
public import QuantumCharacteristicIdentities.PowerSumRecurrence
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Common canonical coefficients in the quantum identities -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators TensorProduct

variable {K I A : Type*} [Field K] [Fintype I] [DecidableEq I] [Ring A] [Algebra K A]
variable {R inv : Matrix (I × I) (I × I) K} {q : K} {p : ℕ}

namespace ClosedEvenHecke

/-- Closedness from the supplied inverse equation. -/
theorem isClosed (h : ClosedEvenHecke R inv q p) : IsUnit (Trace.firstTransposeUnbraided R) :=
  isUnit_iff_exists_inv'.mpr ⟨inv, h.inverse_left⟩

/-- With the paper's parameter hypothesis, the normalizer conditions
follow from the defining braiding and projector conditions. -/
theorem of_not_root_of_unity (hq : q ≠ 0) (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (hne : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0) :
    ClosedEvenHecke R (Trace.firstTransposeUnbraided R)⁻¹ q p := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hclosed
  exact ⟨hq, hquad, hbraid, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd, hne, hnext,
    fun _ hk _ => newtonWeight_ne_zero_of_not_root_of_unity q hq horder hk⟩

/-- The two characteristic identities in the same coefficient sequence.
The only matrix relation on `L` is its reflection equation. -/
theorem newton_and_cayleyHamilton (h : ClosedEvenHecke R inv q p)
    (L : Matrix I I A) (hL : Reflection.Satisfies R L) :
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    let s := fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k)
    (∀ k, 0 < k → k ≤ p + 1 → QuantumNewton q s σ k) ∧
      (∑ i ∈ Finset.range (p + 2), (-L) ^ i * Matrix.scalar I (σ (p + 1 - i))) = 0 :=
  ⟨fun _ hi hp => genericQuantumNewton h.parameter_ne_zero p R inv L h.inverse_left h.hecke h.braid
      hL h.top_ne_zero h.next_eq_zero h.normalizers hi hp,
    genericCayleyHamilton h.parameter_ne_zero p R L h.hecke h.braid h.isClosed hL
      h.top_ne_zero h.next_eq_zero h.normalizers⟩

/-- All the power sums generate the same subalgebra as the canonical
minors through the Hecke rank. -/
theorem adjoin_all_powerSums (h : ClosedEvenHecke R inv q p)
    (L : Matrix I I A) (hL : Reflection.Satisfies R L) :
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    let s := fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k)
    Algebra.adjoin K (Set.range s) = Algebra.adjoin K (degreeValues σ (p + 1)) := by
  let C := Trace.weightOfInverse inv
  let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
  have hs : (fun k => Trace.weighted (q • C) (L ^ k)) = fun k => q • Trace.weighted C (L ^ k) := by
    funext k
    rw [Trace.weighted_scale, Algebra.smul_def]
  have hh := h.newton_and_cayleyHamilton L hL
  dsimp only at hh ⊢
  rw [← hs]
  refine adjoin_weightedPowers_eq_of_cayleyHamilton (q := q) (q • C) L σ rfl ?_ ?_ hh.2
  · exact fun k hi hk => h.normalizers k hi (by omega)
  · rw [hs]
    exact hh.1

/-- All canonical minors in degrees through the rank are fixed by the
actual RTT Hopf coaction (2.6). -/
theorem adjointCoaction_minor (h : ClosedEvenHecke R inv q p) {j : ℕ} (hj : j ≤ p + 1) :
    let L := Reflection.generators R
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    h.adjointCoaction (σ j) = Algebra.TensorProduct.includeRight (σ j) := by
  let L := Reflection.generators R
  let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
  let s := fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k)
  have hh := h.newton_and_cayleyHamilton L (Reflection.generators_satisfy R)
  refine minors_invariant_of_powers_invariant
    (A := Reflection.Algebra R) (B := RTT.Invertible.Algebra R ⊗[K] Reflection.Algebra R)
    (p := p + 1) (s := s) (σ := σ) rfl h.adjointCoaction Algebra.TensorProduct.includeRight
    (fun _ hi hip => h.normalizers _ hi (by omega)) hh.1 ?_ j hj
  intro k _ _
  simpa only [s, map_smul] using
    congrArg (q • ·) (h.adjointCoaction_trace_power k)

/-- A characteristic coefficient as an element of the center. -/
noncomputable def centralMinor (h : ClosedEvenHecke R inv q p) (j : ℕ) (hj : j ≤ p + 1) :
    Subalgebra.center K (Reflection.Algebra R) :=
  ⟨canonicalMatrixMinor q (p + 1) (genericMatrixWord R p (Reflection.generators R))
      (tensorTopProjector R q p) j,
    genericEvenMinors_mem_center h.parameter_ne_zero p R inv h.inverse_left h.inverse_right
      h.hecke h.braid h.top_ne_zero h.next_eq_zero h.normalizers hj⟩

/-- The polynomial in (3.6), with its coefficients in the commutative center. -/
noncomputable def characteristicPolynomial (h : ClosedEvenHecke R inv q p) :
    Polynomial (Subalgebra.center K (Reflection.Algebra R)) :=
  ∑ i ∈ Finset.range (p + 2),
    Polynomial.monomial i ((-1) ^ i * h.centralMinor (p + 1 - i) (Nat.sub_le ..))

/-- The generating matrix is a root of its polynomial over the center. -/
theorem characteristicPolynomial_eval (h : ClosedEvenHecke R inv q p) :
    let F := (Matrix.scalar I).comp (Subalgebra.center K (Reflection.Algebra R)).val.toRingHom
    h.characteristicPolynomial.eval₂ F (Reflection.generators R) = 0 := by
  let L := Reflection.generators R
  let F := (Matrix.scalar I).comp (Subalgebra.center K (Reflection.Algebra R)).val.toRingHom
  have hc (a : Subalgebra.center K (Reflection.Algebra R)) : Commute (F a) L :=
    Matrix.scalar_comm (a : Reflection.Algebra R)
      (fun x => (Subalgebra.mem_center_iff.mp a.property x).symm) L
  change h.characteristicPolynomial.eval₂ F L = 0
  rw [characteristicPolynomial, Polynomial.eval₂_finsetSum]
  convert (h.newton_and_cayleyHamilton L (Reflection.generators_satisfy R)).2 using 1
  apply Finset.sum_congr rfl
  intro i _
  have hn : F (-1) = -1 := by
    have hm := map_neg F (1 : Subalgebra.center K (Reflection.Algebra R))
    simpa only [map_one] using hm
  rw [Polynomial.eval₂_monomial, map_mul, map_pow, hn, mul_assoc,
    (hc _).pow_right i |>.eq, ← mul_assoc, neg_pow L i]
  rfl

end ClosedEvenHecke

end QuantumCharacteristicIdentities
