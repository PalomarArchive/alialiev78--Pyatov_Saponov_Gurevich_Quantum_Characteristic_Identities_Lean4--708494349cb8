module

public import QuantumCharacteristicIdentities.StandardPoissonCasimir
public import QuantumCharacteristicIdentities.StandardPoissonRank

/-!
# The center as infinitesimal conjugation invariants

Over a field of characteristic zero, the generic Hamiltonian image is the
commutator image. Injectivity into the fraction field then turns the
polynomial Hamiltonian equations into all infinitesimal conjugation equations.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private theorem reflectionBracket_right_X (f : MatrixCoordinates (Fin n) K) (b : Fin n × Fin n) :
    reflectionBracket f (X b) =
      ∑ a : Fin n × Fin n, reflectionPoissonMatrix (coordinateMatrix (Fin n) K) a b *
        pderiv a f := by
  simp [reflectionBracket_apply, pderiv_X, Pi.single_apply, mul_ite]

/-- Commuting with the coordinate functions forces every infinitesimal
conjugation derivation to vanish. -/
theorem infinitesimalConjugation_of_reflectionBracket_X
    (f : MatrixCoordinates (Fin n) K)
    (h : ∀ b : Fin n × Fin n, reflectionBracket f (X b) = 0)
    (C : Matrix (Fin n) (Fin n) (MatrixCoordinates (Fin n) K)) :
    let L := coordinateMatrix (Fin n) K
    matrixDirectionDerivation K (C * L - L * C) f = 0 := by
  intro L
  let P := MatrixCoordinates (Fin n) K
  let F := FractionRing P
  let e : P →+* F := algebraMap P F
  let G := matrixGeneric K n
  let W := C.map e * G - G * C.map e
  have hG : L.map e = G := rfl
  have hW : (C * L - L * C).map e = W := by
    change e.mapMatrix (C * L - L * C) = W
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, hG, W]
  have hmem : W ∈ (reflectionPoissonLinear G).range := by
    rw [show (reflectionPoissonLinear G).range = _ from reflectionPoissonLinear_generic_range]
    exact ⟨C.map e, rfl⟩
  obtain ⟨v, hv⟩ := hmem
  have hQ (a b : Fin n × Fin n) :
      reflectionPoissonMatrix G a b = e (reflectionPoissonMatrix L a b) := by
    have he := reflectionPoissonMatrix_map L e
    rw [hG] at he
    exact (congrFun (congrFun he a) b).symm
  apply IsFractionRing.injective P F
  change e (matrixDirectionDerivation K (C * L - L * C) f) = e 0
  rw [map_zero, matrixDirectionDerivation_apply, map_sum]
  calc
    _ = ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
        e (reflectionPoissonMatrix L a b) * e (pderiv a f) * v b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul, ← Matrix.map_apply (f := e), hW, ← hv]
      change (∑ b, reflectionPoissonMatrix G a b * v b) * e (pderiv a f) = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [hQ]; ring
    _ = ∑ b : Fin n × Fin n, e (reflectionBracket f (X b)) * v b := by
      rw [Finset.sum_comm]
      simp only [L, reflectionBracket_right_X, map_sum, map_mul, Finset.sum_mul]
    _ = 0 := by simp [h]

/-- The polynomial center of the first-order reflection biderivation equals
the ring of infinitesimal conjugation invariants. -/
theorem reflectionBracket_central_iff_infinitesimalConjugation
    (f : MatrixCoordinates (Fin n) K) :
    (∀ g : MatrixCoordinates (Fin n) K, reflectionBracket f g = 0) ↔
      ∀ C : Matrix (Fin n) (Fin n) (MatrixCoordinates (Fin n) K),
        let L := coordinateMatrix (Fin n) K
        matrixDirectionDerivation K (C * L - L * C) f = 0 := by
  constructor
  · intro h C
    exact infinitesimalConjugation_of_reflectionBracket_X f (fun b => h (X b)) C
  · intro h g
    unfold reflectionBracket reflectionHamiltonian
    rw [reflectionHamiltonianDirection_eq_commutator]
    apply h

end QuantumCharacteristicIdentities
