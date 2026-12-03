module

public import QuantumCharacteristicIdentities

/-! # Proofs of the submitted statements -/

@[expose] public section

open scoped BigOperators

namespace QuantumCharacteristicIdentities.Palomar

open scoped BigOperators

/-- The 1995 quantum Newton and Cayley–Hamilton identities, with the same characteristic
coefficients in both equations and the explicit 1995 diagonal trace normalization. -/
theorem standardNewtonAndCayleyHamilton {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {q : K} (hq : q ≠ 0) (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (n : ℕ)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (hL : Reflection.Satisfies (standardR q) L) :
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∀ i, 0 < i → i ≤ n + 1 → QuantumNewton q (standardPowerSum1995 q L) σ i) ∧
      (∑ i ∈ Finset.range (n + 2), (-L) ^ i * Matrix.scalar (Fin (n + 1)) (σ (n + 1 - i))) = 0 :=
  standardNewton_and_cayleyHamilton_of_generic hq horder n L hL

end QuantumCharacteristicIdentities.Palomar

namespace QuantumCharacteristicIdentities.Palomar

/-- The 1997 Newton and Cayley–Hamilton identities, with the same sequence of
central coefficients in the universal reflection equation algebra. -/
theorem genericQuantumCharacteristicIdentities
    {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    {q : K} (hq : q ≠ 0) (horder : ∀ k : ℕ, 0 < k → q ^ k ≠ 1)
    (p : ℕ) (R : Matrix (I × I) (I × I) K)
    (hquad : R * R = 1 + (q - q⁻¹) • R)
    (hbraid : Trace.firstPair R * Trace.lastPair R * Trace.firstPair R =
      Trace.lastPair R * Trace.firstPair R * Trace.lastPair R)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (htop : tensorProjector R q (p + 1) ≠ 0)
    (hnext : tensorProjector R q (p + 2) = 0) :
    let L := Reflection.generators R
    let σ := canonicalMatrixMinor q (p + 1) (genericMatrixWord R p L) (tensorTopProjector R q p)
    let s := fun k => q • Trace.weighted (Trace.weightOfInverse (Trace.firstTransposeUnbraided R)⁻¹)
      (L ^ k)
    (∀ k, 0 < k → k ≤ p + 1 → QuantumNewton q s σ k) ∧
      (∑ i ∈ Finset.range (p + 2), (-L) ^ i * Matrix.scalar I (σ (p + 1 - i))) = 0 ∧
      (∀ j, j ≤ p + 1 → σ j ∈ Subalgebra.center K (Reflection.Algebra R)) := by
  have h := ClosedEvenHecke.of_not_root_of_unity hq horder hquad hbraid hclosed htop hnext
  have hident := h.newton_and_cayleyHamilton (Reflection.generators R) (Reflection.generators_satisfy R)
  exact ⟨hident.1, hident.2, fun j hj => (h.centralMinor j hj).property⟩

end QuantumCharacteristicIdentities.Palomar

namespace QuantumCharacteristicIdentities.Palomar

open Module OreLocalization
open scoped OreLocalization

noncomputable section

variable {K : Type*} [Field K]

/-- The standard reflection equation algebra on an `N × N` generating matrix. -/
abbrev StandardAlgebra (q : K) (N : ℕ) :=
  Reflection.Algebra (standardR (ι := Fin N) q)

/-- The positive-degree coefficients of the standard characteristic identity. -/
def characteristicCoefficients (q : K) (n : ℕ) : Set (StandardAlgebra (q : K) (n + 1)) :=
  {a | ∃ k : ℕ, 0 < k ∧ k ≤ n + 1 ∧ universalStandardMinor q n k = a}

variable [CharZero K]

/-- For a parameter of infinite multiplicative order, the entire center is generated
by the standard characteristic coefficients of degrees `1, …, n + 1`. -/
theorem standard_center_generated (q : Kˣ) (n : ℕ)
    (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1) :
    Subalgebra.center K (StandardAlgebra (q : K) (n + 1)) =
      Algebra.adjoin K (characteristicCoefficients (q : K) n) := by
  exact StandardPBW.standardCenter_eq_adjoin_of_not_root_of_unity q hq

/-- The whole center is a polynomial algebra with its variables sent to the
specified characteristic coefficients, listed in descending degree order. -/
theorem standard_center_polynomial (q : Kˣ) (n : ℕ)
    (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1) :
    ∃ e : MvPolynomial (Fin (n + 1)) K ≃ₐ[K]
        Subalgebra.center K (StandardAlgebra (q : K) (n + 1)),
      ∀ j : Fin (n + 1), (e (MvPolynomial.X j)).val =
        universalStandardMinor (q : K) n (n + 1 - j.val) := by
  exact ⟨StandardPBW.standardCenterEquiv q n hq, StandardPBW.standardCenterEquiv_X q n hq⟩

/-- For any nonzero parameter, the monomials in the entries of the generating matrix,
ordered lexicographically by row and then column, form a basis. -/
theorem standard_pbw (q : Kˣ) (N : ℕ) :
    let R := standardR (ι := Fin N) (q : K)
    let L := Reflection.generators R
    ∃ b : Basis ({w : List (Fin N × Fin N) // w.Pairwise (fun a b => toLex a ≤ toLex b)})
        K (StandardAlgebra (q : K) N),
      ∀ w, b w = (w.val.map fun a => L a.1 a.2).prod := by
  exact ⟨StandardPBW.standardOrderedBasis q, StandardPBW.standardOrderedBasis_apply q⟩

/-- The standard reflection equation algebra has no zero divisors at every nonzero
parameter in characteristic zero, including roots of unity. -/
theorem standard_no_zero_divisors (q : Kˣ) (N : ℕ) :
    NoZeroDivisors (StandardAlgebra (q : K) N) := by
  exact StandardPBW.standard_noZeroDivisors q

/-- In dimension `n+1` the normalized quantum determinant is `q^(-n)` times
 the characteristic coefficient of degree `n+1`. -/
def normalizedDeterminant (q : K) (n : ℕ) : StandardAlgebra (q : K) (n + 1) :=
  algebraMap K (StandardAlgebra (q : K) (n + 1)) (q ^ (1 - ((n + 1 : ℕ) : ℤ))) *
    universalStandardMinor q n (n + 1)

/-- The determinant denominators are its nonnegative powers. -/
def determinantPowers (q : K) (n : ℕ) : Submonoid (StandardAlgebra (q : K) (n + 1)) :=
  Submonoid.powers (normalizedDeterminant q n)

/-- Central determinant powers satisfy the Ore condition with no change of denominator. -/
@[instance_reducible]
def determinantOreSet (q : Kˣ) (n : ℕ) (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1) :
    OreSet (determinantPowers (q : K) n) := by
  have hdet : normalizedDeterminant (q : K) n ∈
      Subalgebra.center K (StandardAlgebra (q : K) (n + 1)) := by
    unfold normalizedDeterminant
    refine (Subalgebra.center K _).mul_mem ((Subalgebra.center K _).algebraMap_mem _) ?_
    rw [standard_center_generated q n hq]
    exact Algebra.subset_adjoin ⟨n + 1, Nat.succ_pos _, le_rfl, rfl⟩
  have h (r : StandardAlgebra (q : K) (n + 1)) (s : determinantPowers (q : K) n) :
      Commute r (s : StandardAlgebra (q : K) (n + 1)) := by
    obtain ⟨j, hj⟩ := s.property
    rw [← hj]
    exact (show Commute r (normalizedDeterminant (q : K) n) from
      Subalgebra.mem_center_iff.mp hdet r).pow_right j
  exact ⟨fun a b s he => ⟨s, (h a s).symm.eq.trans (he.trans (h b s).eq)⟩,
    fun r _ => r, fun _ s => s, fun r s => (h r s).symm.eq⟩

/-- The center of the Ore algebra obtained by inverting the normalized determinant
is generated by the images of the same characteristic coefficients and the inverse
of the determinant. Here `a /ₒ 1` is the localization map and `1 /ₒ d` is the inverse. -/
theorem standard_localized_center (q : Kˣ) (n : ℕ)
    (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1) :
    letI := determinantOreSet q n hq
    let A := StandardAlgebra (q : K) (n + 1)
    let S := determinantPowers (q : K) n
    let B := OreLocalization S A
    let d : S := ⟨normalizedDeterminant (q : K) n, Submonoid.mem_powers _⟩
    Subalgebra.center K B = Algebra.adjoin K
      ((fun a : A => (a /ₒ (1 : S) : B)) '' characteristicCoefficients (q : K) n ∪
        {(1 : A) /ₒ d}) := by
  exact StandardPBW.standardLocalizedCenter_eq_adjoin q n hq

end

end QuantumCharacteristicIdentities.Palomar
