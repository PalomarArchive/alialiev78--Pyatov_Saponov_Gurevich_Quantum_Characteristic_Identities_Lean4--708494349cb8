module

public import QuantumCharacteristicIdentities.StandardCenterIndependence
public import QuantumCharacteristicIdentities.StandardLaurentGrading
public import QuantumCharacteristicIdentities.StandardPBWFiber
import all Mathlib.Algebra.Polynomial.Basic

/-! # Homogeneity and nonvanishing of the standard characteristic coefficients -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open BraidWord

noncomputable section

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem ascending_eq_of_eq_at_positive {M : Type*} [Monoid M]
    (r s : ℕ → M) (h : ∀ i, 0 < i → r i = s i) (a d : ℕ) (ha : 0 < a) :
    ascending r a d = ascending s a d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => rw [ascending, ascending, h a ha, ih (a + 1) (by omega)]

private theorem matrixContraction_scalar_left {D : Type*} [Fintype D] [DecidableEq D]
    (u v : D → K) (c : A) (hc : ∀ a : A, Commute c a) (M : Matrix D D A) :
    matrixContraction u v (Matrix.scalar D c * M) = c * matrixContraction u v M := by
  let V : Matrix Unit D A := Trace.scalarRow v
  let U : Matrix D Unit A := Trace.scalarColumn u
  change (V * (Matrix.scalar D c * M) * U) () () = c * (V * M * U) () ()
  rw [← Matrix.mul_assoc V, ← Matrix.scalar_comm c hc V,
    Matrix.mul_assoc (Matrix.scalar Unit c) V M,
    Matrix.mul_assoc (Matrix.scalar Unit c) (V * M) U, Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Scaling the reflection matrix by a central scalar multiplies its `j`-th
characteristic coefficient by the `j`-th power of the scalar. -/
theorem standardMinor1995_mul_central (q : K) (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (c : A) (hc : ∀ a : A, Commute c a) (j : ℕ) :
    standardMinor1995 q n (standardMatrixWord q n (fun i k => c * L i k)) j =
      c ^ j * standardMinor1995 q n (standardMatrixWord q n L) j := by
  rw [standardMinor1995, standardMinor1995]
  by_cases hj : j = 0
  · simp [hj]
  simp only [hj, ite_false]
  let P : Matrix (StandardTensor n) (StandardTensor n) A := Matrix.scalar _ c
  let r := standardMatrixWord q n L
  let s := standardMatrixWord q n (fun i k => c * L i k)
  have h0 : s 0 = P * r 0 := by
    apply Matrix.ext
    rintro ⟨i, u⟩ ⟨k, v⟩
    change Trace.liftFirst (Matrix.of (fun i k => c * L i k)) (i, u) (k, v) = _
    rw [show r 0 = Trace.liftFirst L from rfl, show P = Matrix.scalar _ c from rfl,
      Matrix.scalar_apply, Matrix.diagonal_mul]
    by_cases huv : u = v <;> simp [Trace.liftFirst, huv]
  have hw : ascending s 0 j = P * ascending r 0 j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [ascending, ascending, h0, mul_assoc,
      ascending_eq_of_eq_at_positive s r (fun i hi => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        rfl) 1 j Nat.one_pos]
  rw [show ascending (standardMatrixWord q n (fun i k => c * L i k)) 0 j = _ from hw]
  rw [(Matrix.scalar_commute c hc (ascending r 0 j)).mul_pow, ← map_pow,
    matrixContraction_scalar_left _ _ _ (fun a => (hc a).pow_left j)]
  exact (mul_smul_comm ..).symm

private theorem standardMinor_map_central_multiple {B : Type*} [Ring B] [Algebra K B]
    (q : K) (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (f g : A →ₐ[K] B)
    (c : B) (hc : ∀ a : B, Commute c a) (hfg : L.map f = fun i k => c * L.map g i k) (j : ℕ) :
    f (standardMinor1995 q n (standardMatrixWord q n L) j) =
      c ^ j * g (standardMinor1995 q n (standardMatrixWord q n L) j) := by
  rw [standardMinor1995_map_hom q n L f j, standardMinor1995_map_hom q n L g j, hfg]
  exact standardMinor1995_mul_central q n _ c hc j

/-- The concrete characteristic coefficient is homogeneous of its stated degree
for the grading by length of a word in the generators. -/
theorem standardMinor_polynomialScaling (q : K) (n j : ℕ) :
    reflectionPolynomialScaling (standardR (ι := Fin (n + 1)) q) (universalStandardMinor q n j) =
      Polynomial.X ^ j * Polynomial.C (universalStandardMinor q n j) := by
  let R := standardR (ι := Fin (n + 1)) q
  let G := Reflection.generators R
  let f := reflectionPolynomialScaling R
  let C : Reflection.Algebra R →ₐ[K] Polynomial (Reflection.Algebra R) := Polynomial.CAlgHom
  have hm : G.map f = fun i k => Polynomial.X * G.map C i k :=
    Matrix.ext (reflectionPolynomialScaling_generator R)
  exact standardMinor_map_central_multiple (B := Polynomial (Reflection.Algebra R))
    q n G f C Polynomial.X Polynomial.commute_X hm j

/-- The coefficient of the exact degree is the minor, and all other
degree projections vanish. -/
theorem standardMinor_degreeProjection (q : K) (n j d : ℕ) :
    reflectionDegreeProjection (standardR (ι := Fin (n + 1)) q) d (universalStandardMinor q n j) =
      if d = j then universalStandardMinor q n j else 0 := by
  change (reflectionPolynomialScaling _ (universalStandardMinor q n j)).coeff d = _
  rw [standardMinor_polynomialScaling, Polynomial.X_pow_mul_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]

open StandardPBW in
/-- A coordinate of the standard characteristic coefficient can only be
nonzero at a word of the corresponding length. -/
theorem standardMinor_orderedCoord_eq_zero_of_length_ne [CharZero K] (q : Kˣ) (n j : ℕ)
    (w : OrderedWord (Fin (n + 1))) (hw : w.val.length ≠ j) :
    (standardOrderedBasis q).coord w (universalStandardMinor (q : K) n j) = 0 := by
  classical
  let R := standardR (ι := Fin (n + 1)) (q : K)
  let b := standardOrderedBasis (I := Fin (n + 1)) q
  let d := w.val.length
  let p := reflectionDegreeProjection R d
  have hc : (b.coord w).comp p = b.coord w := by
    apply b.ext
    intro u
    have hb : b u = wordProduct (Reflection.generators R) u.val := standardOrderedBasis_apply q u
    rw [LinearMap.comp_apply, hb]
    rw [show p (wordProduct (Reflection.generators R) u.val) = _ from
      reflectionDegreeProjection_word R d u.val]
    by_cases h : d = u.val.length
    · rw [ite_eq_left h]
    · have huw : u ≠ w := by
        intro h'; subst u
        exact h rfl
      rw [ite_eq_right h, map_zero, ← hb, Module.Basis.coord_apply, b.repr_self_apply, ite_eq_right huw]
  change b.coord w (universalStandardMinor (q : K) n j) = _
  rw [← hc, LinearMap.comp_apply]
  change b.coord w (reflectionDegreeProjection R d (universalStandardMinor (q : K) n j)) = _
  rw [standardMinor_degreeProjection, ite_eq_right hw, map_zero]

/-- Every positive characteristic coefficient is nonzero by specializing
it to the determinant in its own rank. -/
theorem universalStandardMinor_ne_zero_of_pos_le {q : K} (hq : q ≠ 0) (n : ℕ)
    (hd : q + q⁻¹ ≠ 0) (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight q k ≠ 0)
    {j : ℕ} (hj : 0 < j) (hjn : j ≤ n + 1) : universalStandardMinor q n j ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨d, hn⟩ : ∃ d, n = d + m := ⟨n - m, (Nat.sub_add_cancel (by omega : m ≤ n)).symm⟩
  subst n
  intro hz
  have hs : StandardCorner.specialize q d (m + 1) (universalStandardMinor q (d + m) (m + 1)) =
      universalStandardMinor q m (m + 1) :=
    StandardCorner.specialize_minor hq d m hd hw le_rfl
  rw [hz, map_zero] at hs
  exact universalStandardMinor_top_ne_zero hq m hd (fun k hk hkm => hw k hk (by omega)) hs.symm

end

end QuantumCharacteristicIdentities
