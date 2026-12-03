module

public import QuantumCharacteristicIdentities.ClassicalReflection
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-! # Independence of the classical characteristic coefficients -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The matrix of independent coordinate functions. -/
noncomputable def classicalCoordinateMatrix (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin (n + 1) × Fin (n + 1)) K) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- At the classical parameter, evaluation at the positive-degree standard
minors is a homomorphism to the universal reflection-equation algebra. -/
noncomputable def classicalMinorHom (n : ℕ) : MvPolynomial (Fin (n + 1)) K →ₐ[K]
    Reflection.Algebra (standardR (ι := Fin (n + 1)) (1 : K)) :=
  classicalReflectionEquiv.symm.toAlgHom.comp (MvPolynomial.aeval fun j : Fin (n + 1) =>
    standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n (classicalCoordinateMatrix (K := K) n)) (j.val + 1))

omit [CharZero K] in
/-- The polynomial variables evaluate to the corresponding standard minors. -/
theorem classicalMinorHom_X (n : ℕ) (j : Fin (n + 1)) :
    classicalMinorHom (K := K) n (MvPolynomial.X j) =
      standardMinor1995 (1 : K) n
        (standardMatrixWord (1 : K) n (Reflection.generators (standardR (1 : K)))) (j.val + 1) := by
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) (Reflection.Algebra (standardR (1 : K))) :=
    Reflection.generators (standardR (1 : K))
  have hG : G.map classicalReflectionEquiv.toAlgHom = classicalCoordinateMatrix (K := K) n := by
    ext i j : 1
    exact classicalReflectionEquiv_generators (K := K) i j
  apply classicalReflectionEquiv.injective
  simp only [classicalMinorHom, AlgHom.comp_apply, MvPolynomial.aeval_X, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
  exact (standardMinor1995_map_hom (1 : K) n G classicalReflectionEquiv.toAlgHom
    (j.val + 1)).trans (congrArg
      (fun M => standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n M) (j.val + 1)) hG) |>.symm

private theorem classicalMinor_diagonal (n : ℕ) (d : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K)
    (j : ℕ) (hj : j ≤ n + 1) :
    standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n (Matrix.diagonal d)) j =
      (Finset.univ.val.map d).esymm j := by
  let m := Finset.univ.val.map d
  have hm : m.card = n + 1 := by simp [m]
  have hprod : (m.map (fun t => Polynomial.X - Polynomial.C t)).prod =
      (Matrix.diagonal d).charpoly := by
    rw [Matrix.charpoly_diagonal]
    simp only [m, Multiset.map_map, Finset.prod_map_val, Function.comp_apply]
  rw [standardMinor_one_eq_charpoly_coeff n _ j hj, ← hprod,
    Multiset.prod_X_sub_C_coeff m (show n + 1 - j ≤ m.card by omega), hm, tsub_tsub_cancel_of_le hj,
    ← mul_assoc, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_mul]

/-- The classical coefficients of degrees one through the matrix size are
algebraically independent in the universal reflection-equation algebra. -/
theorem classicalMinorHom_injective (n : ℕ) : Function.Injective (classicalMinorHom (K := K) n) := by
  let I := Fin (n + 1)
  let d : I → MvPolynomial I K := MvPolynomial.X
  let f : MvPolynomial (I × I) K →ₐ[K] MvPolynomial I K :=
    MvPolynomial.aeval fun ij => Matrix.diagonal d ij.1 ij.2
  let g : MvPolynomial I K →ₐ[K] MvPolynomial (I × I) K := MvPolynomial.aeval fun j : I =>
    standardMinor1995 (1 : K) n (standardMatrixWord (1 : K) n (classicalCoordinateMatrix (K := K) n)) (j.val + 1)
  have hf : (classicalCoordinateMatrix (K := K) n).map f = Matrix.diagonal d := by
    ext i j : 1
    exact MvPolynomial.aeval_X (R := K) (fun ij : I × I => Matrix.diagonal d ij.1 ij.2) (i, j)
  have hcomp : f.comp g = (MvPolynomial.symmetricSubalgebra I K).val.comp
      (MvPolynomial.esymmAlgHom I K (n + 1)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [g, AlgHom.comp_apply, MvPolynomial.aeval_X, Subalgebra.val_apply]
    rw [standardMinor1995_map_hom, hf, classicalMinor_diagonal n d (j.val + 1) (by omega)]
    rw [MvPolynomial.esymmAlgHom_apply]
    simp only [MvPolynomial.aeval_X, MvPolynomial.esymm_eq_multiset_esymm]
    rfl
  have hi : Function.Injective (f.comp g) := by
    rw [hcomp]
    exact Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective K le_rfl)
  have hg : Function.Injective g := fun _ _ h => hi (congrArg f h)
  exact classicalReflectionEquiv.symm.injective.comp hg

end QuantumCharacteristicIdentities
