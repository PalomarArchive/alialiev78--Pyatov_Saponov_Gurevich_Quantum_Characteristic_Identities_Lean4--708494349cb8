module

public import QuantumCharacteristicIdentities.EpsilonTrace
public import QuantumCharacteristicIdentities.MatrixNewton
public import QuantumCharacteristicIdentities.PowerSumRecurrence
public import QuantumCharacteristicIdentities.StandardMatrixLegs

/-! # Newton identities in the standard 1995 normalization -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped BigOperators
open BraidWord

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Separate the first tensor index from the remaining `n` indices. -/
abbrev StandardTensor (n : ℕ) := Fin (n + 1) × (Fin n → Fin (n + 1))

/-- Standard Levi-Civita tensor in the product indexing of the first-leg trace. -/
def standardTopColumn (q : K) (n : ℕ) (a : StandardTensor n) : K :=
  tensorEpsilon q (Fin.cons a.1 a.2)

/-- Dual Levi-Civita tensor in the product indexing of the first-leg trace. -/
noncomputable def standardTopCovector (q : K) (n : ℕ) (a : StandardTensor n) : K :=
  tensorEpsilonCovector q (n + 1) (Fin.cons a.1 a.2)

theorem standardTop_pairing (q : K) (n : ℕ) (hnorm : tensorEpsilonSquaredNorm q (n + 1) ≠ 0) :
    ∑ a, standardTopCovector q n a * standardTopColumn q n a = 1 := by
  exact ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin (n + 1))).sum_comp
    (fun a => tensorEpsilonCovector q (n + 1) a * tensorEpsilon q a)).trans
    (tensorEpsilonCovector_pairing q (n + 1) hnorm)

/-- Minor (2.7) with `α_j` from (2.12), in terms of the unnormalized covector. -/
noncomputable def standardMinor1995 (q : K) (n : ℕ) (r : ℕ → Matrix (StandardTensor n) (StandardTensor n) A)
    (j : ℕ) : A :=
  if j = 0 then 1 else (minorNormalization q (n + 1) j / tensorEpsilonSquaredNorm q (n + 1)) •
    matrixContraction (standardTopColumn q n) (standardTopColumn q n) (ascending r 0 j ^ j)

theorem standardMinor1995_eq (q : K) (n : ℕ) (r : ℕ → Matrix (StandardTensor n) (StandardTensor n) A) :
    standardMinor1995 q n r = matrixMinor q (n + 1) r (standardTopColumn q n) (standardTopCovector q n) := by
  funext j
  by_cases hj : j = 0
  · subst j
    rfl
  · rw [standardMinor1995, ite_eq_right hj]
    have hcov : standardTopCovector q n =
        fun a => (tensorEpsilonSquaredNorm q (n + 1))⁻¹ * standardTopColumn q n a := by
      funext a
      change ((tensorEpsilonSquaredNorm q (n + 1))⁻¹ • tensorEpsilon q) (Fin.cons a.1 a.2) = _
      rw [Pi.smul_apply, smul_eq_mul, standardTopColumn]
    rw [hcov]
    exact (matrixMinor_unnormalized q (n + 1) r (standardTopColumn q n)
      (tensorEpsilonSquaredNorm q (n + 1)) (Nat.pos_of_ne_zero hj)).symm

/-- Equation (2.11) with the exact explicit diagonal trace (2.4) and
unnormalized minor formula (2.7), using the adjacent operator realization. -/
theorem standardQuantumNewton1995 {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (r : ℕ → Matrix (StandardTensor n) (StandardTensor n) A)
    (hL : r 0 = Trace.liftFirst L)
    (hquad : ∀ k, 0 < k → k < n + 1 → r k * r k = 1 + (q - q⁻¹) • r k)
    (braid : ∀ k, 0 < k → k + 1 < n + 1 → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l < n + 1 → Commute (r k) (r l))
    (reflection : 1 < n + 1 → r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (hP : (Trace.scalarColumn (standardTopColumn q n) * Trace.scalarRow (standardTopCovector q n) :
      Matrix (StandardTensor n) (StandardTensor n) A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • r (k + 1)) (q ^ 2) (n + 1))
    (hweight : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n + 1) :
    QuantumNewton q (fun k => algebraMap K A (q ^ (1 - (n + 1 : ℕ) : ℤ)) *
      standardTrace1995 q (L ^ k)) (standardMinor1995 q n r) i := by
  have hnorm : tensorEpsilonSquaredNorm q (n + 1) ≠ 0 := by
    apply tensorEpsilonSquaredNorm_ne_zero q hq
    intro k hk
    apply mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega))
  let u := standardTopColumn q n
  let v := standardTopCovector q n
  have hN := matrixQuantumNewton hq r u v (standardTop_pairing q n hnorm)
    hquad braid far reflection hP hweight hi hin
  have hs : (fun k => newtonWeight q (n + 1) • matrixContraction u v (r 0 ^ k)) =
      (fun k => algebraMap K A (q ^ (1 - (n + 1 : ℕ) : ℤ)) * standardTrace1995 q (L ^ k)) := by
    funext k
    rw [hL, matrixContraction_liftFirst_pow, standardPowerSum1995_eq q hq, standardTrace1997]
    have hC : (newtonWeight q (n + 1) / q) • Trace.topWeight u v =
        Trace.weightOfInverse (standardRPartialTranspose (ι := Fin (n + 1)) q)⁻¹ := by
      have hcoeff : qInteger q (n + 1) / q ^ (n + 1) = newtonWeight q (n + 1) / q := by
        rw [qInteger, Nat.add_sub_cancel, pow_succ]
        exact mul_div_mul_left _ _ (pow_ne_zero _ hq)
      rw [← hcoeff]
      exact standardTopWeight_eq_closed q hq n hnorm
    rw [← hC, Trace.weighted_scale, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hq, Algebra.smul_def]
  rw [← hs, standardMinor1995_eq]
  exact hN

/-- The standard normalized power sums of (2.6). -/
def standardPowerSum1995 (q : K) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (k : ℕ) : A :=
  algebraMap K A (q ^ (1 - (n : ℤ))) * standardTrace1995 q (L ^ k)

/-- The Newton identity (2.11) in any realization of the standard reflection
equation algebra. All tensor operators and minors are the concrete standard ones. -/
theorem standardMatrixQuantumNewton1995 {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hL : Reflection.Satisfies (standardR q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hweight : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n + 1) :
    QuantumNewton q (standardPowerSum1995 q L) (standardMinor1995 q n (standardMatrixWord q n L)) i := by
  have hn (k : ℕ) (hk : k < n + 1) : qInteger q (k + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega))
  exact standardQuantumNewton1995 hq n L (standardMatrixWord q n L)
    (standardMatrixWord_zero q n L) (standardMatrixWord_quad q hq n L)
    (standardMatrixWord_braid q hq n L) (standardMatrixWord_distant q n L)
    (standardMatrixWord_reflection q n L hL) (standardMatrixWord_top_eq q hq n L hdiag hn)
    hweight hi hin

/-- The two sets of standard generators yield the same subalgebra. -/
theorem standardAdjoin_eq_of_newton {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hL : Reflection.Satisfies (standardR q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hweight : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0) :
    Algebra.adjoin K (degreeValues (standardPowerSum1995 q L) (n + 1)) =
      Algebra.adjoin K (degreeValues (standardMinor1995 q n (standardMatrixWord q n L)) (n + 1)) :=
  adjoin_degreeValues_eq_of_newton rfl hweight (fun _ hi hin =>
    standardMatrixQuantumNewton1995 hq n L hL hdiag hweight hi hin)

/-- The concrete standard minors are central in the universal reflection
equation algebra. -/
theorem standardMinors1995_mem_center {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hweight : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    {i : ℕ} (hin : i ≤ n + 1) :
    standardMinor1995 q n (standardMatrixWord q n
      (Reflection.generators (standardR (ι := Fin (n + 1)) q))) i ∈
      Subalgebra.center K (Reflection.Algebra (standardR (ι := Fin (n + 1)) q)) :=
  minors_mem_center_of_newton rfl hweight
    (fun _ hi hj => standardMatrixQuantumNewton1995 hq n _
      (Reflection.generators_satisfy (standardR q)) hdiag hweight hi hj)
    (fun k _ _ => standardPowerSum1995_mem_center q hq k) i hin

/-- In the standard realization, the 1997 Newton relation uses the same
minors and the closed trace normalization. -/
theorem standardMatrixQuantumNewton1997 {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hL : Reflection.Satisfies (standardR q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hweight : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hin : i ≤ n + 1) :
    QuantumNewton q (fun k => q • standardTrace1997 q (L ^ k))
      (matrixMinor q (n + 1) (standardMatrixWord q n L) (standardTopColumn q n) (standardTopCovector q n)) i := by
  have htrace : standardPowerSum1995 q L = fun k => q • standardTrace1997 q (L ^ k) := by
    funext k
    simpa only [standardPowerSum1995, Algebra.smul_def] using standardPowerSum1995_eq q hq L k
  rw [← htrace, ← standardMinor1995_eq]
  exact standardMatrixQuantumNewton1995 hq n L hL hdiag hweight hi hin

/-- The characteristic identity and the standard Newton relation express
all trace powers in the subalgebra generated by the contracted minors. -/
theorem standardAdjoin_all_eq_of_cayleyHamilton {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hL : Reflection.Satisfies (standardR q) L) (hdiag : q + q⁻¹ ≠ 0)
    (hweight : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    (hCH : (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1))
      (standardMinor1995 q n (standardMatrixWord q n L) (n + 1 - i))) = 0) :
    Algebra.adjoin K (Set.range (standardPowerSum1995 q L)) =
      Algebra.adjoin K (degreeValues (standardMinor1995 q n (standardMatrixWord q n L)) (n + 1)) := by
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    q ^ (1 - (n + 1 : ℕ) : ℤ) • Matrix.diagonal (standardDEntry q)
  have hC : (fun j => Trace.weighted C (L ^ j)) = standardPowerSum1995 q L := by
    funext j
    change Trace.weighted (_ • Matrix.diagonal (standardDEntry q)) (L ^ j) = _
    exact Trace.weighted_scale _ _ _
  rw [← hC]
  apply adjoin_weightedPowers_eq_of_cayleyHamilton C L _ rfl hweight _ hCH
  rw [hC]
  exact fun _ hi hin => standardMatrixQuantumNewton1995 hq n L hL hdiag hweight hi hin

end QuantumCharacteristicIdentities
