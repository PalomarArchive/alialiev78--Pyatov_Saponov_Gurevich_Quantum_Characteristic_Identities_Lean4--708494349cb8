module

public import QuantumCharacteristicIdentities.StandardPoissonCenter
public import QuantumCharacteristicIdentities.StandardPoissonDirection

/-! # Specializing infinitesimal conjugation invariants

An identity on the generic polynomial matrix gives the corresponding
directional derivative identities after any extension of coefficients.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix MvPolynomial

section CommRing

variable {I K A : Type*} [Fintype I] [LinearOrder I]
  [CommRing K] [CommRing A] [Algebra K A]

/-- Polynomial infinitesimal invariance specializes to arbitrary matrices and
arbitrary matrix directions in every commutative coefficient algebra. -/
theorem matrixDirectionalDerivative_commutator_eq_zero_of_polynomial
    (p : MatrixCoordinates I K)
    (h : ∀ C : Matrix I I (MatrixCoordinates I K), let X₀ := coordinateMatrix I K
      matrixDirectionDerivation K (C * X₀ - X₀ * C) p = 0)
    (L D : Matrix I I A) :
    matrixDirectionalDerivative p L (D * L - L * D) = 0 := by
  let X₀ := coordinateMatrix I K
  let ev : MatrixCoordinates I K →ₐ[K] A :=
    MvPolynomial.aeval fun a : I × I => L a.1 a.2
  have hL : X₀.map ev = L := by
    ext i j
    exact MvPolynomial.aeval_X (fun a : I × I => L a.1 a.2) (i,j)
  have hsingle (i j : I) :
      matrixDirectionalDerivative p L (Matrix.single i j 1 * L - L * Matrix.single i j 1) = 0 := by
    let C : Matrix I I (MatrixCoordinates I K) := Matrix.single i j 1
    have hC : C.map ev = Matrix.single i j 1 := by
      ext a b
      by_cases hab : a = i ∧ b = j <;> simp [C, Matrix.single, hab]
    have he : (C * X₀ - X₀ * C).map ev = Matrix.single i j 1 * L - L * Matrix.single i j 1 := by
      change ev.mapMatrix (C * X₀ - X₀ * C) = _
      rw [map_sub, map_mul, map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply, hL, hC]
    have hz : ev (matrixDirectionDerivation K (C * X₀ - X₀ * C) p) = 0 := by
      rw [show matrixDirectionDerivation K (C * X₀ - X₀ * C) p = 0 from h C, map_zero]
    rw [← he, matrixDirectionalDerivative_apply]
    simpa only [matrixDirectionDerivation_apply, map_sum, map_mul, Matrix.map_apply] using hz
  refine Matrix.induction_on' D ?_ ?_ ?_
  · simp
  · intro V W hV hW
    rw [show (V + W) * L - L * (V + W) =
        (V * L - L * V) + (W * L - L * W) by rw [add_mul, mul_add]; abel,
      map_add, hV, hW, add_zero]
  · intro i j c
    rw [← show c • (Matrix.single i j (1 : A)) = Matrix.single i j c by simp [Matrix.smul_single],
      smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, hsingle, smul_zero]

end CommRing

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

/-- A central polynomial is infinitesimally invariant over all coefficient
algebras of the ground field. -/
theorem reflectionBracket_central_infinitesimal_over_algebra {n : ℕ}
    (p : MatrixCoordinates (Fin n) K)
    (h : ∀ g : MatrixCoordinates (Fin n) K, reflectionBracket p g = 0)
    (L D : Matrix (Fin n) (Fin n) A) :
    matrixDirectionalDerivative p L (D * L - L * D) = 0 :=
  matrixDirectionalDerivative_commutator_eq_zero_of_polynomial p
    ((reflectionBracket_central_iff_infinitesimalConjugation p).mp h) L D

end QuantumCharacteristicIdentities
