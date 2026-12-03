module

public import QuantumCharacteristicIdentities.StandardPoisson
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Casimirs of the semiclassical reflection relation

The polynomial biderivation uses the first-order reflection coefficient
matrix. Its characteristic coefficients vanish under every Hamiltonian
derivation, as follows from first-order conjugation.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix MvPolynomial
open scoped BigOperators

variable {I K : Type*} [Fintype I] [LinearOrder I] [CommRing K]

/-- Polynomial functions of the entries of an indexed square matrix. -/
abbrev MatrixCoordinates (I K : Type*) [CommRing K] := MvPolynomial (I × I) K

/-- The universal matrix of coordinate variables. -/
noncomputable def coordinateMatrix (I K : Type*) [CommRing K] : Matrix I I (MatrixCoordinates I K) :=
  of fun i j => X (i, j)

variable (K)

/-- The derivation in the given polynomial matrix direction. -/
noncomputable def matrixDirectionDerivation (V : Matrix I I (MatrixCoordinates I K)) :
    Derivation K (MatrixCoordinates I K) (MatrixCoordinates I K) :=
  MvPolynomial.mkDerivation K fun a => V a.1 a.2

omit [Fintype I] [LinearOrder I] in
@[simp]
theorem matrixDirectionDerivation_X (V : Matrix I I (MatrixCoordinates I K)) (i j : I) :
    matrixDirectionDerivation K V (X (i,j)) = V i j := by
  simp [matrixDirectionDerivation]

theorem matrixDirectionDerivation_apply (V : Matrix I I (MatrixCoordinates I K))
    (p : MatrixCoordinates I K) :
    matrixDirectionDerivation K V p = ∑ a : I × I, V a.1 a.2 * pderiv a p := by
  have h : matrixDirectionDerivation K V =
      ∑ a : I × I, V a.1 a.2 • pderiv a := by
    apply MvPolynomial.derivation_ext
    intro a
    rcases a with ⟨i,j⟩
    change _ = (∑ a : I × I, V a.1 a.2 • pderiv a).toLinearMap (X (i,j))
    simp [Derivation.coe_sum_linearMap, LinearMap.sum_apply,
      pderiv_X, Pi.single_apply, mul_ite]
  rw [h]
  change (∑ a : I × I, V a.1 a.2 • pderiv a).toLinearMap p = _
  simp [Derivation.coe_sum_linearMap, LinearMap.sum_apply, smul_eq_mul]

/-- Hamiltonian derivation with the second argument fixed. -/
noncomputable def reflectionHamiltonian (g : MatrixCoordinates I K) :
    Derivation K (MatrixCoordinates I K) (MatrixCoordinates I K) :=
  matrixDirectionDerivation K
    (reflectionHamiltonianDirection (coordinateMatrix I K) (of fun i j => pderiv (j,i) g))

variable {K}

/-- The bilinear differential operation from the first-order reflection matrix. -/
noncomputable def reflectionBracket (f g : MatrixCoordinates I K) : MatrixCoordinates I K :=
  reflectionHamiltonian K g f

theorem reflectionBracket_apply (f g : MatrixCoordinates I K) :
    reflectionBracket f g =
      ∑ a : I × I, ∑ b : I × I,
        reflectionPoissonMatrix (coordinateMatrix I K) a b * pderiv a f * pderiv b g := by
  unfold reflectionBracket reflectionHamiltonian
  rw [matrixDirectionDerivation_apply]
  simp only [reflectionHamiltonianDirection, Matrix.of_apply, Finset.sum_mul, Prod.mk.eta]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

@[simp]
theorem reflectionBracket_X_X (a b : I × I) :
    reflectionBracket (X a : MatrixCoordinates I K) (X b) =
      reflectionPoissonMatrix (coordinateMatrix I K) a b := by
  simp [reflectionBracket_apply, pderiv_X, Pi.single_apply, mul_ite]

theorem reflectionBracket_skew (f g : MatrixCoordinates I K) :
    reflectionBracket f g = -reflectionBracket g f := by
  rw [reflectionBracket_apply, reflectionBracket_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [reflectionPoissonMatrix_skew (coordinateMatrix I K) a b]
  ring

theorem reflectionBracket_mul_left (f g h : MatrixCoordinates I K) :
    reflectionBracket (f * g) h =
      f * reflectionBracket g h + g * reflectionBracket f h := by
  exact (reflectionHamiltonian K h).leibniz f g

theorem reflectionBracket_mul_right (f g h : MatrixCoordinates I K) :
    reflectionBracket f (g * h) =
      g * reflectionBracket f h + h * reflectionBracket f g := by
  rw [reflectionBracket_skew f (g * h), reflectionBracket_mul_left, neg_add,
    ← mul_neg, ← mul_neg, ← reflectionBracket_skew f h, ← reflectionBracket_skew f g]

section Invariance

private def derivationDualAlgHom (D : Derivation K (MatrixCoordinates I K) (MatrixCoordinates I K)) :
    MatrixCoordinates I K →ₐ[K] TrivSqZeroExt (MatrixCoordinates I K) (MatrixCoordinates I K) where
  toFun f := (f, D f)
  map_one' := TrivSqZeroExt.ext rfl D.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext rfl D.map_zero
  map_mul' f g := TrivSqZeroExt.ext rfl (by
    change D (f * g) = f • D g + (MulOpposite.op g) • D f
    simpa only [op_smul_eq_smul] using D.leibniz f g)
  map_add' f g := TrivSqZeroExt.ext rfl (D.map_add f g)
  commutes' k := TrivSqZeroExt.ext rfl (D.map_algebraMap k)

omit [LinearOrder I] in
private theorem infinitesimal_mul_inl {R : Type*} [CommRing R]
    (P Q : Matrix I I R) :
    (P.map TrivSqZeroExt.inr * Q.map TrivSqZeroExt.inl :
        Matrix I I (TrivSqZeroExt R R)) = (P * Q).map TrivSqZeroExt.inr := by
  ext i j <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum,
    TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_comm]

omit [LinearOrder I] in
private theorem infinitesimal_inl_mul {R : Type*} [CommRing R]
    (P Q : Matrix I I R) :
    (P.map TrivSqZeroExt.inl * Q.map TrivSqZeroExt.inr :
        Matrix I I (TrivSqZeroExt R R)) = (P * Q).map TrivSqZeroExt.inr := by
  ext i j <;> simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum,
    TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

omit [LinearOrder I] in
private theorem infinitesimal_mul_infinitesimal {R : Type*} [CommRing R]
    (P Q : Matrix I I R) :
    (P.map TrivSqZeroExt.inr * Q.map TrivSqZeroExt.inr : Matrix I I (TrivSqZeroExt R R)) = 0 := by
  ext i j <;> simp [Matrix.mul_apply]

/-- An infinitesimal conjugation derivation kills every characteristic coefficient. -/
theorem matrixDirectionDerivation_charpoly_coeff
    (C : Matrix I I (MatrixCoordinates I K)) (n : ℕ) :
    let X₀ := coordinateMatrix I K
    matrixDirectionDerivation K (C * X₀ - X₀ * C) (X₀.charpoly.coeff n) = 0 := by
  intro X₀
  let R := MatrixCoordinates I K
  let A := TrivSqZeroExt R R
  let A₀ : Matrix I I A := X₀.map TrivSqZeroExt.inl
  let E : Matrix I I A := C.map TrivSqZeroExt.inr
  have hE : E * E = 0 := infinitesimal_mul_infinitesimal _ _
  let U : (Matrix I I A)ˣ :=
    ⟨1 + E, 1 - E,
      by simp only [add_mul, mul_sub, one_mul, mul_one, hE]; abel,
      by simp only [sub_mul, mul_add, one_mul, mul_one, hE, sub_zero]; abel⟩
  let D := matrixDirectionDerivation K (C * X₀ - X₀ * C)
  have hmap : X₀.map (derivationDualAlgHom D).toRingHom = (U : Matrix I I A) * A₀ * (↑(U⁻¹) : Matrix I I A) := by
    change _ = (1 + E) * A₀ * (1 - E)
    have hex : E * A₀ * E = 0 := by
      rw [show E * A₀ = (C * X₀).map TrivSqZeroExt.inr from infinitesimal_mul_inl _ _]
      exact infinitesimal_mul_infinitesimal _ _
    calc
      _ = A₀ + (C * X₀).map TrivSqZeroExt.inr - (X₀ * C).map TrivSqZeroExt.inr := by
        apply Matrix.ext
        intro i j
        apply TrivSqZeroExt.ext
        · change (X (i,j) : R) = (X₀ i j + 0 - 0)
          simp [X₀, coordinateMatrix]
        · change D (X (i,j)) = 0 + (C * X₀) i j - (X₀ * C) i j
          simp [D]
      _ = (1 + E) * A₀ * (1 - E) := by
        rw [← show E * A₀ = (C * X₀).map TrivSqZeroExt.inr from infinitesimal_mul_inl _ _,
          ← show A₀ * E = (X₀ * C).map TrivSqZeroExt.inr from infinitesimal_inl_mul _ _]
        simp only [add_mul, mul_sub, one_mul, mul_one, hex, add_zero]
  have hp : X₀.charpoly.map (derivationDualAlgHom D).toRingHom =
      X₀.charpoly.map (TrivSqZeroExt.inlHom R R) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hmap]
    change ((U : Matrix I I A) * A₀ * (↑(U⁻¹) : Matrix I I A)).charpoly = A₀.charpoly
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
  have hcoeff := congrArg (fun p : Polynomial A => (p.coeff n).snd) hp
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at hcoeff
  exact hcoeff

/-- Every coefficient of the ordinary characteristic polynomial is a Casimir
for the polynomial operation induced by the first-order reflection relation. -/
theorem reflectionBracket_charpoly_coeff (g : MatrixCoordinates I K) (n : ℕ) :
    reflectionBracket ((coordinateMatrix I K).charpoly.coeff n) g = 0 := by
  unfold reflectionBracket reflectionHamiltonian
  rw [reflectionHamiltonianDirection_eq_commutator]
  apply matrixDirectionDerivation_charpoly_coeff

end Invariance

end QuantumCharacteristicIdentities
