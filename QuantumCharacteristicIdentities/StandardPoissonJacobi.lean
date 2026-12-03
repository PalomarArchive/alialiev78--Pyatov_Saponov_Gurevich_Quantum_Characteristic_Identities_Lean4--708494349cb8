module

public import QuantumCharacteristicIdentities.StandardPoissonCasimir
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Checking the reflection Jacobi identity on coordinates

The Jacobiator of the skew polynomial biderivation is a derivation in each
argument. Consequently Jacobi extends from the coordinate functions.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open MvPolynomial

variable {I K : Type*} [Fintype I] [LinearOrder I] [CommRing K]

/-- The cyclic expression in the Jacobi identity. -/
noncomputable def reflectionJacobiator
    (f g h : MatrixCoordinates I K) : MatrixCoordinates I K :=
  reflectionBracket (reflectionBracket f g) h +
    reflectionBracket (reflectionBracket g h) f +
    reflectionBracket (reflectionBracket h f) g

theorem reflectionJacobiator_cyclic (f g h : MatrixCoordinates I K) :
    reflectionJacobiator f g h = reflectionJacobiator g h f := by
  unfold reflectionJacobiator
  abel

/-- In its first argument the Jacobiator is a commutator of derivations
minus a Hamiltonian derivation. -/
noncomputable def reflectionJacobiatorDerivation (g h : MatrixCoordinates I K) :
    Derivation K (MatrixCoordinates I K) (MatrixCoordinates I K) :=
  ⁅reflectionHamiltonian K h, reflectionHamiltonian K g⁆ -
    reflectionHamiltonian K (reflectionBracket g h)

theorem reflectionJacobiatorDerivation_apply (f g h : MatrixCoordinates I K) :
    reflectionJacobiatorDerivation g h f = reflectionJacobiator f g h := by
  rw [reflectionJacobiatorDerivation, Derivation.sub_apply, Derivation.commutator_apply]
  change reflectionBracket (reflectionBracket f g) h -
      reflectionBracket (reflectionBracket f h) g -
      reflectionBracket f (reflectionBracket g h) = _
  unfold reflectionJacobiator
  rw [reflectionBracket_skew (reflectionBracket g h) f, reflectionBracket_skew h f]
  have hneg (p : MatrixCoordinates I K) : reflectionBracket (-p) g = -reflectionBracket p g :=
    map_neg (reflectionHamiltonian K g) p
  rw [hneg]
  abel

private theorem reflectionJacobiator_extend_first (g h : MatrixCoordinates I K)
    (hc : ∀ a : I × I, reflectionJacobiator (X a) g h = 0) :
    ∀ f : MatrixCoordinates I K, reflectionJacobiator f g h = 0 := by
  have he : reflectionJacobiatorDerivation g h = 0 := by
    apply MvPolynomial.derivation_ext
    intro a
    rw [reflectionJacobiatorDerivation_apply, hc a]
    rfl
  intro f
  rw [← reflectionJacobiatorDerivation_apply, he]
  rfl

/-- Jacobi on coordinate triples suffices to establish it on all polynomials. -/
theorem reflectionJacobiator_eq_zero_of_coordinates
    (hc : ∀ a b c : I × I, reflectionJacobiator (X a : MatrixCoordinates I K) (X b) (X c) = 0)
    (f g h : MatrixCoordinates I K) :
    reflectionJacobiator f g h = 0 := by
  have h₁ (b c : I × I) (x : MatrixCoordinates I K) :
      reflectionJacobiator x (X b) (X c) = 0 :=
    reflectionJacobiator_extend_first _ _ (fun a => hc a b c) x
  have h₂ (c : I × I) (x y : MatrixCoordinates I K) :
      reflectionJacobiator x y (X c) = 0 := by
    rw [reflectionJacobiator_cyclic]
    apply reflectionJacobiator_extend_first
    intro b
    rw [← reflectionJacobiator_cyclic x (X b) (X c)]
    exact h₁ b c x
  rw [← reflectionJacobiator_cyclic h f g]
  apply reflectionJacobiator_extend_first
  intro c
  rw [reflectionJacobiator_cyclic]
  exact h₂ c f g

end QuantumCharacteristicIdentities
