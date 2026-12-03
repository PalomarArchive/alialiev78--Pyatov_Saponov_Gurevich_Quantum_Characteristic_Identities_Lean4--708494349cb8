module

public import QuantumCharacteristicIdentities.CanonicalMinors
public import QuantumCharacteristicIdentities.GenericCharacteristic
public import QuantumCharacteristicIdentities.GenericMatrixLegs
public import QuantumCharacteristicIdentities.GenericNewton
public import QuantumCharacteristicIdentities.StandardNewton

/-!
# Comparison of the general and standard presentations

For the standard `R`-matrix, the generic tensor word is the previously
constructed standard word in all tensor degrees. In top degree the
projector contraction recovers the 1995 normalization of the quantum
minors.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped BigOperators

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A] [Fintype I] [LinearOrder I]

/-- The split standard matrix word is the specialization of the generic
word to the standard `R`-matrix, including its conventions outside the
bounded range. -/
theorem genericMatrixWord_standard (q : K) (n : ℕ) (L : Matrix I I A) :
    genericMatrixWord (standardR q) n L = standardMatrixWord q n L := by
  funext i
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [genericMatrixWord_succ, standardMatrixWord_succ]
      rw [show tensorAdjacent (standardR (ι := I) q) 1 i = 1 from rfl, map_one]
      have h : standardAdjacent (ι := I) q 1 i = 1 := by
        simp only [standardAdjacent, dite_eq_right (show ¬ i + 1 < 1 by omega)]
      rw [h, map_one]
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero =>
        have he : genericPairEquiv (I := I) n = tensorTwoHeadEquiv (ι := I) n := by
          apply Equiv.ext
          rintro ⟨⟨a, b⟩, u⟩
          rfl
        rw [genericMatrixWord_one_reindex, standardMatrixWord_one_reindex, he]
      | succ i =>
        ext ⟨a, u⟩ ⟨b, v⟩
        rw [genericMatrixWord_later_apply, standardMatrixWord_later_apply]
        have h := congrArg (fun M : Matrix (I × (Fin n → I)) (I × (Fin n → I)) A =>
          M (u 0, Fin.tail u) (v 0, Fin.tail v)) (ih (i + 1))
        simp only [genericMatrixWord_succ, genericTensorMatrixHom_apply, standardMatrixWord_succ,
          tensorMatrixHom_apply, LinearMap.toMatrixAlgEquiv'_apply, Fin.cons_self_tail] at h ⊢
        rw [h]

/-- The unsplit tensor generator is the matrix of the standard adjacent
operator in the coordinate basis of tensor words. -/
theorem tensorAdjacent_standard_toMatrix (q : K) (n i : ℕ) :
    tensorAdjacent (standardR (ι := I) q) n i =
      LinearMap.toMatrixAlgEquiv' (standardAdjacent q n i) := by
  cases n with
  | zero =>
    rw [show tensorAdjacent (standardR (ι := I) q) 0 i = 1 from rfl]
    have h : standardAdjacent (ι := I) q 0 i = 1 := by
      simp only [standardAdjacent, dite_eq_right (Nat.not_lt_zero _)]
    rw [h, map_one]
  | succ n =>
    ext u v
    have hword := congrFun (genericMatrixWord_standard q n (0 : Matrix I I K)) (i + 1)
    have h := congrArg (fun M : Matrix (I × (Fin n → I)) (I × (Fin n → I)) K =>
      M (u 0, Fin.tail u) (v 0, Fin.tail v)) hword
    simpa only [genericMatrixWord_succ, genericTensorMatrixHom_apply, standardMatrixWord_succ,
      tensorMatrixHom_apply, LinearMap.toMatrixAlgEquiv'_apply, Fin.cons_self_tail,
      Algebra.algebraMap_self_apply] using h

/-- Projectors in every degree agree between the general tensor matrices
and the standard endomorphism presentation. -/
theorem tensorProjector_standard_toMatrix (q : K) (n : ℕ) :
    tensorProjector (standardR (ι := I) q) q n = LinearMap.toMatrixAlgEquiv' (standardProjector q n) := by
  let f : Module.End K ((Fin n → I) → K) →ₐ[K] Matrix (Fin n → I) (Fin n → I) K :=
    LinearMap.toMatrixAlgEquiv'.toAlgHom
  change tensorProjector (standardR (ι := I) q) q n = f (standardProjector q n)
  rw [tensorProjector, standardProjector, Hecke.paperProjector, Hecke.antisymmetrizer_map]
  simp only [tensorAdjacent_standard_toMatrix, map_smul, f, AlgEquiv.coe_toAlgHom]

/-- For the standard symmetry, the canonical projectors meet the top
nonvanishing and next vanishing conditions used in the even-rank results. -/
theorem tensorProjector_standard_top_nonzero_and_next_zero (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    tensorProjector (standardR (ι := Fin n) q) q n ≠ 0 ∧
      tensorProjector (standardR (ι := Fin n) q) q (n + 1) = 0 := by
  rw [tensorProjector_standard_toMatrix, tensorProjector_standard_toMatrix]
  constructor
  · intro h
    have hz : standardProjector (ι := Fin n) q n = 0 :=
      LinearMap.toMatrixAlgEquiv'.injective (h.trans (map_zero _).symm)
    have hr := standardProjector_top_rank q hq n hdiag (fun k hk => hn k (by omega))
    rw [hz, LinearMap.range_zero, finrank_bot] at hr
    exact Nat.zero_ne_one hr
  · rw [standardProjector_next_zero q hq n hdiag hn, map_zero]

/-- The scalar top projector of the standard symmetry is the tensor and
covector of the 1995 presentation in the same coordinates. -/
theorem tensorTopProjector_standard_eq (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    tensorTopProjector (standardR (ι := Fin (n + 1)) q) q n =
      (Trace.scalarColumn (standardTopColumn q n) * Trace.scalarRow (standardTopCovector q n) :
        Matrix (StandardTensor n) (StandardTensor n) K) := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := 0
  have hP := genericMatrixWord_top_eq q (standardR q) n L
  rw [genericMatrixWord_standard] at hP
  have hmap : Trace.mapScalar (tensorTopProjector (standardR (ι := Fin (n + 1)) q) q n) =
      tensorTopProjector (standardR (ι := Fin (n + 1)) q) q n := by
    ext i j
    exact (Algebra.algebraMap_self_apply (tensorTopProjector (standardR q) q n i j))
  rw [hmap] at hP
  exact hP.trans (standardMatrixWord_top_eq q hq n L hdiag hn).symm

/-- The common projector-defined coefficient specializes exactly to the
1995 quantum minor, with its original normalization. -/
theorem canonicalMatrixMinor_standard_eq (q : K) (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    canonicalMatrixMinor q (n + 1) (genericMatrixWord (standardR q) n L)
      (tensorTopProjector (standardR q) q n) = standardMinor1995 q n (standardMatrixWord q n L) := by
  rw [genericMatrixWord_standard, standardMinor1995_eq]
  exact canonicalMatrixMinor_eq q (n + 1) _ _ _ _ (tensorTopProjector_standard_eq q hq n hdiag hn).symm

/-- The power sums from the general closure weight agree with those of
1995 in every degree, including the factor of `q` in the trace scaling. -/
theorem genericPowerSum_standard_eq (q : K) (hq : q ≠ 0) {n : ℕ}
    (L : Matrix (Fin n) (Fin n) A) :
    (fun k => q • Trace.weighted
      (Trace.weightOfInverse (Trace.firstTransposeUnbraided (standardR q))⁻¹) (L ^ k)) =
    standardPowerSum1995 q L := by
  funext k
  change q • standardTrace1997 q (L ^ k) = standardPowerSum1995 q L k
  rw [Algebra.smul_def, standardPowerSum1995, standardPowerSum1995_eq q hq]

/-- On the standard symmetry, the closed even Newton and characteristic
identities both use the original 1995 coefficient sequence. -/
theorem standardNewton_and_cayleyHamilton_of_generic {q : K} (hq : q ≠ 0)
    (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (hL : Reflection.Satisfies (standardR q) L) :
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∀ i, 0 < i → i ≤ n + 1 → QuantumNewton q (standardPowerSum1995 q L) σ i) ∧
      (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) = 0 := by
  have hdiag : q + q⁻¹ ≠ 0 := by
    intro h
    have hd := congrArg (fun x => q * x) h
    rw [mul_add, mul_inv_cancel₀ hq, mul_zero, ← pow_two] at hd
    have hsq : q ^ 2 = -(1 : K) := eq_neg_iff_add_eq_zero.mpr hd
    apply horder 4 (by omega)
    rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, neg_sq, one_pow]
  have hw (j : ℕ) (hj : 0 < j) : newtonWeight q j ≠ 0 :=
    newtonWeight_ne_zero_of_not_root_of_unity q hq horder hj
  have hn (j : ℕ) : qInteger q (j + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (hw _ (by omega))
  obtain ⟨hne, hnext⟩ := tensorProjector_standard_top_nonzero_and_next_zero
    q hq (n + 1) hdiag (fun j _ => hn j)
  have hclose : IsUnit (Trace.firstTransposeUnbraided (standardR (ι := Fin (n + 1)) q)) :=
    standardR_closed q hq
  have hσ := canonicalMatrixMinor_standard_eq q hq n L hdiag (fun j _ => hn j)
  constructor
  · intro i hi hin
    have hN := genericQuantumNewton_of_not_root_of_unity hq n horder (standardR q) L hclose
      (standardR_hecke q hq) (standardR_yang_baxter_trace q hq) hL hne hnext hi hin
    rw [genericPowerSum_standard_eq q hq, hσ] at hN
    exact hN
  · have hCH := genericCayleyHamilton_of_not_root_of_unity hq horder n (standardR q) L
      (standardR_hecke q hq) (standardR_yang_baxter_trace q hq) hclose hL hne hnext
    dsimp only at hCH ⊢
    rw [hσ] at hCH
    exact hCH

end QuantumCharacteristicIdentities
