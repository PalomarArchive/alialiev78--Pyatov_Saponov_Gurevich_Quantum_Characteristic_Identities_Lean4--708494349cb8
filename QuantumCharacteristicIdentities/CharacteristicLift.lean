module

public import QuantumCharacteristicIdentities.CharacteristicMatrix
public import QuantumCharacteristicIdentities.MatrixNewton

/-!
# Constant matrix coefficients in the characteristic word

The braid matrices, generating matrix, and outer factors of the alternating
projector lift to constant polynomials. The scalar coefficient of each
smaller word is then the constant embedding of its original contraction.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Polynomial
open scoped Polynomial QuantumCharacteristicIdentities BigOperators

namespace Hecke

variable {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- Transport the Hecke relations along an algebra homomorphism. -/
def System.map {z : K} {n : ℕ} (s : System K A z n) (f : A →ₐ[K] B) : System K B z n where
  T i := f (s.T i)
  quadratic i hi := by
    simpa only [map_mul, map_add, map_smul, map_one] using congrArg f (s.quadratic i hi)
  braid i hi := by simpa only [map_mul] using congrArg f (s.braid i hi)
  distant i j hij hj := (s.distant i j hij hj).map f

@[simp] theorem System.map_T {z : K} {n : ℕ} (s : System K A z n) (f : A →ₐ[K] B) (i : ℕ) :
    (s.map f).T i = f (s.T i) := rfl

@[simp] theorem System.map_originalGenerator (q : K) {n : ℕ} (s : System K A (q ^ 2) n)
    (f : A →ₐ[K] B) (i : ℕ) : (s.map f).originalGenerator q i = f (s.originalGenerator q i) := by
  simp only [originalGenerator, map_T, map_smul]

end Hecke

variable {K A D : Type*} [Field K] [Ring A] [Algebra K A] [Fintype D] [DecidableEq D]

/-- The coefficient ring as a constant-polynomial subalgebra. -/
noncomputable def constantPolynomial : A →ₐ[K] A[X] where
  toRingHom := C
  commutes' _ := rfl

@[simp] theorem constantPolynomial_apply (a : A) : constantPolynomial (K := K) a = C a := rfl

/-- Regard all entries of a tensor braid system as constant polynomials. -/
noncomputable def constantPolynomialSystem {z : K} {n : ℕ}
    (s : Hecke.System K (Matrix D D A) z n) : Hecke.System K (Matrix D D A[X]) z n :=
  s.map (constantPolynomial (K := K)).mapMatrix

@[simp] theorem constantPolynomialSystem_T {z : K} {n : ℕ}
    (s : Hecke.System K (Matrix D D A) z n) (i : ℕ) :
    (constantPolynomialSystem s).T i = (s.T i).map C := rfl

theorem constantPolynomialSystem_commute {z : K} {n : ℕ}
    (s : Hecke.System K (Matrix D D A) z n) (L₁ : Matrix D D A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L₁) (i : ℕ) (hi : 0 < i) (hin : i < n) :
    Commute ((constantPolynomialSystem s).T i) (L₁.map C) :=
  (hL i hi hin).map (constantPolynomial (K := K)).mapMatrix

theorem constantPolynomialSystem_reflection {z : K} {n : ℕ}
    (s : Hecke.System K (Matrix D D A) z n) (L₁ : Matrix D D A)
    (hre : s.T 0 * L₁ * s.T 0 * L₁ = L₁ * s.T 0 * L₁ * s.T 0) :
    (constantPolynomialSystem s).T 0 * L₁.map C * (constantPolynomialSystem s).T 0 * L₁.map C =
      L₁.map C * (constantPolynomialSystem s).T 0 * L₁.map C * (constantPolynomialSystem s).T 0 := by
  simpa only [Matrix.map_mul, constantPolynomialSystem_T] using congrArg (fun M : Matrix D D A => M.map C) hre

theorem constantPolynomialSystem_projector {z : K} {n : ℕ}
    (s : Hecke.System K (Matrix D D A) z n) (p : ℕ) :
    Hecke.antisymmetrizer (constantPolynomialSystem s).T z p =
      (Hecke.antisymmetrizer s.T z p).map C := by
  let f : Matrix D D A →ₐ[K] Matrix D D A[X] := (constantPolynomial (K := K)).mapMatrix
  have hT : (constantPolynomialSystem s).T = fun i => f (s.T i) :=
    funext (constantPolynomialSystem_T s)
  calc
    _ = Hecke.antisymmetrizer (fun i => f (s.T i)) z p :=
      congrArg (fun t => Hecke.antisymmetrizer t z p) hT
    _ = f (Hecke.antisymmetrizer s.T z p) := (Hecke.antisymmetrizer_map f s.T z p).symm
    _ = _ := rfl

/-- Minor of order `j`, obtained from the normalized contraction in (3.2).
At order zero this is the normalized pairing, hence equals one. -/
def contractedCharacteristicCoefficient {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n) (L₁ : Matrix D D A)
    (U : Matrix D Unit A) (V : Matrix Unit D A) (j : ℕ) : A :=
  (minorNormalization q (n + 1) j •
    (V * (L₁ * Hecke.chain (s.originalGenerator q) 0 (j - 1)) ^ j * U)) () ()

theorem contractedCharacteristicCoefficient_zero {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n) (L₁ : Matrix D D A)
    (U : Matrix D Unit A) (V : Matrix Unit D A) (hVU : V * U = 1)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0) :
    contractedCharacteristicCoefficient q s L₁ U V 0 = 1 := by
  have hNorm : minorNormalization q (n + 1) 0 = 1 := by
    simpa [minorNormalization, weightFactorial] using
      div_self (weightFactorial_ne_zero q hw (le_refl (n + 1)))
  simp [contractedCharacteristicCoefficient, hNorm, hVU]

/-- The characteristic identity and the quantum Newton identities use the
same contracted minors when supplied with the same braid system and caps. -/
theorem contractedCharacteristicCoefficient_eq_matrixMinor {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n) (L₁ : Matrix D D A)
    (r : ℕ → Matrix D D A) (hr₀ : r 0 = L₁)
    (hr : ∀ i, r (i + 1) = s.originalGenerator q i)
    (u v : D → K) (hvu : ∑ i, v i * u i = 1)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0) :
    contractedCharacteristicCoefficient q s L₁ (Trace.scalarColumn u) (Trace.scalarRow v) =
      matrixMinor q (n + 1) r u v := by
  have htail (a k : ℕ) : BraidWord.ascending r (a + 1) k = Hecke.word (s.originalGenerator q) a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [BraidWord.ascending, hr, Hecke.word_succ, ih]
  funext j
  cases j with
  | zero => rw [contractedCharacteristicCoefficient_zero q s L₁ _ _
      (Trace.scalar_row_column_eq_one u v hvu) hw, matrixMinor_zero]
  | succ j =>
    have hword : BraidWord.ascending r 0 (j + 1) = L₁ * Hecke.chain (s.originalGenerator q) 0 j := by
      rw [BraidWord.ascending, hr₀, htail]
      simp only [Hecke.chain, Nat.sub_zero]
    simp only [matrixMinor, Nat.succ_ne_zero, ↓reduceIte, hword, matrixContraction,
      contractedCharacteristicCoefficient, Nat.add_sub_cancel, Matrix.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk]

private theorem matrix_constant_smul {I J : Type*} (r : K) (M : Matrix I J A) :
    (r • M).map C = r • M.map C := by
  apply Matrix.ext
  intro i j
  exact map_smul (constantPolynomial (K := K)) r (M i j)

private theorem constantPolynomialSystem_chain {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n) (a b : ℕ) :
    Hecke.chain ((constantPolynomialSystem s).originalGenerator q) a b =
      (Hecke.chain (s.originalGenerator q) a b).map C := by
  unfold Hecke.chain
  rw [show (constantPolynomialSystem s).originalGenerator q =
    (fun i => (constantPolynomial (K := K)).mapMatrix (s.originalGenerator q i)) by
      funext i
      exact Hecke.System.map_originalGenerator q s _ i]
  exact (Hecke.word_map (constantPolynomial (K := K)).mapMatrix (s.originalGenerator q) a (b - a)).symm

/-- The smaller contractions inside the polynomial calculation are the
constant embeddings of the minors in the original reflection equation algebra. -/
theorem constantPolynomialSystem_minor {n : ℕ} (q : K)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n) (L₁ : Matrix D D A)
    (U : Matrix D Unit A) (V : Matrix Unit D A) (j : ℕ) :
    minorNormalization q (n + 1) j •
      (V.map C * (L₁.map C * Hecke.chain ((constantPolynomialSystem s).originalGenerator q) 0 (j - 1)) ^ j * U.map C) =
        Matrix.scalar Unit (C (contractedCharacteristicCoefficient q s L₁ U V j)) := by
  rw [constantPolynomialSystem_chain, ← Matrix.map_mul, ← Matrix.map_pow, ← Matrix.map_mul,
    ← Matrix.map_mul, ← matrix_constant_smul]
  ext ⟨⟩ ⟨⟩
  simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, contractedCharacteristicCoefficient]

/-- Compute the scalar polynomial of the characteristic word from the
actual contracted minors of the original tensor system. -/
theorem characteristicWord_scalar_contraction_lift {n : ℕ} (q : K) (hq : q ≠ 0)
    (s : Hecke.System K (Matrix D D A) (q ^ 2) n) (L₁ : Matrix D D A)
    (hL : ∀ i, 0 < i → i < n → Commute (s.T i) L₁)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0)
    (U : Matrix D Unit A) (V : Matrix Unit D A) (hVU : V * U = 1)
    (hUV : U * V = Hecke.antisymmetrizer s.T (q ^ 2) (n + 1)) :
    V.map C * paperCharacteristicWord q (constantPolynomialSystem s) (L₁.map C) matrixIndeterminate * U.map C =
      Matrix.scalar Unit (signedCharacteristicPolynomial (n + 1)
        (contractedCharacteristicCoefficient q s L₁ U V)) := by
  apply characteristicWord_scalar_contraction q hq _ _ (constantPolynomialSystem_commute s L₁ hL) hw
  · rw [← Matrix.map_mul, hVU]
    exact map_one (C : A →+* A[X]).mapMatrix
  · rw [constantPolynomialSystem_projector, ← Matrix.map_mul, hUV]
  · exact fun j _ => constantPolynomialSystem_minor q s L₁ U V j

end QuantumCharacteristicIdentities
