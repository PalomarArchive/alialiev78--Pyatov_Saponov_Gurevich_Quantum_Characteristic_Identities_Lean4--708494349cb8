module

public import QuantumCharacteristicIdentities.EpsilonMatrix
public import QuantumCharacteristicIdentities.Newton
public import Mathlib.Data.Fintype.Pi

/-!
# Squared normalization of the standard quantum Levi-Civita tensor

The scalar contraction of its covariant and contravariant forms is the
quantum factorial times the power of `q` given in the 1995 article.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Both copies of the standard alternating tensor use the same coefficients.
The squared norm is the algebraic contraction, without conjugation. -/
noncomputable def tensorEpsilonSquaredNorm (q : K) (n : Nat) : K :=
  ∑ w : Fin n → Fin n, (tensorEpsilon q w) ^ 2

theorem tensorEpsilonSquaredNorm_eq_geometric (q : K) (n : Nat) :
    tensorEpsilonSquaredNorm q n =
      ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (q ^ 2) ^ j := by
  classical
  let injectiveWords : Finset (Fin n → Fin n) := Finset.univ.filter Function.Injective
  let permutations := (List.finRange n).permutations'
  have hsupport : tensorEpsilonSquaredNorm q n =
      ∑ w ∈ injectiveWords, (tensorEpsilon q w) ^ 2 := by
    unfold tensorEpsilonSquaredNorm
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w _ hw
    have hn : ¬(List.ofFn w).Nodup := fun h => hw (by simp [List.nodup_ofFn.mp h])
    simp [tensorEpsilon, quantumEpsilon, hn]
  have hperm : (∑ w ∈ injectiveWords, (tensorEpsilon q w) ^ 2) =
      ∑ u ∈ permutations.toFinset, (quantumEpsilon q u) ^ 2 := by
    refine Finset.sum_bij (fun w _ => List.ofFn w) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      have hi : Function.Injective w := by simpa [injectiveWords] using hw
      exact List.mem_toFinset.mpr (List.mem_permutations'.mpr
        (perm_finRange_of_nodup (List.nodup_ofFn.mpr hi) List.length_ofFn))
    · intro w _ w' _ h
      exact List.ofFn_injective h
    · intro u hu
      have hup : u.Perm (List.finRange n) :=
        List.mem_permutations'.mp (List.mem_toFinset.mp hu)
      have hul : u.length = n := hup.length_eq.trans List.length_finRange
      have hword : (List.ofFn (wordToTensor u hul)).Nodup := by
        rw [ofFn_wordToTensor]
        exact hup.nodup_iff.mpr (List.nodup_finRange n)
      have hi : Function.Injective (wordToTensor u hul) := List.nodup_ofFn.mp hword
      refine ⟨wordToTensor u hul, by simp [injectiveWords, hi], ?_⟩
      exact ofFn_wordToTensor u hul
  have hnd : permutations.Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ (List.nodup_finRange n))
  rw [hsupport, hperm, List.sum_toFinset _ hnd]
  exact quantumEpsilon_squared_sum q n

/-- The printed normalization (q^{n(n-1)/2}[n]_q!), with the quantum
factorial defined by the symmetric quantum integers. -/
theorem tensorEpsilonSquaredNorm_eq_factorial (q : K) (hq : q ≠ 0) (n : Nat) :
    tensorEpsilonSquaredNorm q n = q ^ (n * (n - 1) / 2) * qFactorial q n := by
  rw [tensorEpsilonSquaredNorm_eq_geometric]
  simp_rw [← qInteger_succ_mul_pow q hq]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id, qFactorial]
  exact mul_comm _ _

theorem tensorEpsilonSquaredNorm_ne_zero (q : K) (hq : q ≠ 0) (n : Nat)
    (hquantum : ∀ i < n, qInteger q (i + 1) ≠ 0) : tensorEpsilonSquaredNorm q n ≠ 0 := by
  rw [tensorEpsilonSquaredNorm_eq_factorial q hq n, qFactorial]
  exact mul_ne_zero (pow_ne_zero _ hq) (Finset.prod_ne_zero_iff.mpr fun i hi =>
    hquantum i (Finset.mem_range.mp hi))

/-- The covector dual to the increasing-coordinate-normalized standard tensor. -/
noncomputable def tensorEpsilonCovector (q : K) (n : Nat) : (Fin n → Fin n) → K :=
  (tensorEpsilonSquaredNorm q n)⁻¹ • tensorEpsilon q

open Matrix

theorem tensorEpsilonCovector_pairing (q : K) (n : Nat)
    (hnorm : tensorEpsilonSquaredNorm q n ≠ 0) :
    dotProduct (tensorEpsilonCovector q n) (tensorEpsilon q) = 1 := by
  rw [tensorEpsilonCovector, smul_dotProduct, smul_eq_mul]
  have hnorm' : dotProduct (tensorEpsilon (ι := Fin n) (n := n) q) (tensorEpsilon q) =
      tensorEpsilonSquaredNorm q n := by
    simp [dotProduct, tensorEpsilonSquaredNorm, pow_two]
  rw [hnorm', inv_mul_cancel₀ hnorm]

/-- The outer-product projector on the top sign line, in the normalization
of the paired tensors in Gurevich–Pyatov–Saponov (2.21). -/
noncomputable def standardTopSignProjector (q : K) (n : Nat) :
    Matrix (Fin n → Fin n) (Fin n → Fin n) K :=
  vecMulVec (tensorEpsilon q) (tensorEpsilonCovector q n)

theorem standardTopSignProjector_idempotent (q : K) (n : Nat)
    (hnorm : tensorEpsilonSquaredNorm q n ≠ 0) :
    standardTopSignProjector q n * standardTopSignProjector q n = standardTopSignProjector q n := by
  rw [standardTopSignProjector, vecMulVec_mul_vecMulVec, tensorEpsilonCovector_pairing q n hnorm,
    one_smul]

end QuantumCharacteristicIdentities
