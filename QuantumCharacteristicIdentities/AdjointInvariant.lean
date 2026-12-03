module

public import QuantumCharacteristicIdentities.RTTConventions
public import QuantumCharacteristicIdentities.StandardNewton
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Group.Commute.Units

/-! # The adjoint action on the reflection equation algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace
open scoped BigOperators
variable {K A I : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Fintype I] [DecidableEq I]

/-- The trace identity (2.12) for adjoint conjugation, under the doubled
antipode relation for the trace weight and the antipode inverse equation.
The entries of `X` commute with those in the other tensor factor. -/
theorem weighted_adjoint_of_twist (C : Matrix I I K) (T S U X : Matrix I I A)
    (htwist : (mapScalar C : Matrix I I A) * T = U * mapScalar C)
    (hRev : ∀ j l, ∑ i, U i j * S l i = if j = l then 1 else 0)
    (hComm : ∀ j l b c, Commute (X j l) (S b c)) :
    weighted C (T * X * S) = weighted C X := by
  let D : Matrix I I A := mapScalar C
  let Y : Matrix I I A := D * X
  have hc (j l b c : I) : Commute (Y j l) (S b c) := by
    change Commute ((D * X) j l) (S b c)
    rw [Matrix.mul_apply]
    apply Commute.sum_left
    intro k _
    have hD : Commute (D j k) (S b c) := Algebra.commutes (C j k) (S b c)
    exact hD.mul_left (hComm k l b c)
  rw [← trace_mapScalar_mul, ← trace_mapScalar_mul]
  calc
    Matrix.trace (D * (T * X * S)) = Matrix.trace ((U * Y) * S) := by
      dsimp only [Y]
      rw [← Matrix.mul_assoc D, ← Matrix.mul_assoc D, htwist, Matrix.mul_assoc U]
    _ = ∑ i, ∑ l, ∑ j, (U i j * Y j l) * S l i := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ i, ∑ l, ∑ j, (U i j * S l i) * Y j l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, (hc j l l i).eq, ← mul_assoc]
    _ = ∑ j, ∑ l, ∑ i, (U i j * S l i) * Y j l := by
      calc
        _ = ∑ l, ∑ i, ∑ j, (U i j * S l i) * Y j l := Finset.sum_comm
        _ = ∑ l, ∑ j, ∑ i, (U i j * S l i) * Y j l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = Matrix.trace Y := by
      simp only [← Finset.sum_mul, hRev, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag_apply]

private theorem commute_entry_powers (X S : Matrix I I A)
    (h : ∀ j l b c, Commute (X j l) (S b c)) (n : ℕ) :
    ∀ j l b c, Commute ((X ^ n) j l) (S b c) := by
  induction n with
  | zero =>
    intro j l b c
    by_cases hjl : j = l <;> simp [hjl, Commute.one_left, Commute.zero_left]
  | succ n ih =>
    intro j l b c
    rw [pow_succ, Matrix.mul_apply]
    apply Commute.sum_left
    intro i _
    exact (ih j i b c).mul_left (h i l b c)

private theorem adjoint_pow (T S X : Matrix I I A) (hTS : T * S = 1) (hST : S * T = 1) (n : ℕ) :
    (T * X * S) ^ n = T * X ^ n * S := by
  induction n with
  | zero => simp [hTS]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      _ = T * X ^ n * (S * T) * X * S := by simp only [mul_assoc]
      _ = _ := by rw [hST, mul_one, mul_assoc T]

/-- Every trace power is invariant under the same adjoint conjugation. -/
theorem weighted_adjoint_pow_of_twist (C : Matrix I I K) (T S U X : Matrix I I A)
    (hTS : T * S = 1) (hST : S * T = 1)
    (htwist : (mapScalar C : Matrix I I A) * T = U * mapScalar C)
    (hRev : ∀ j l, ∑ i, U i j * S l i = if j = l then 1 else 0)
    (hComm : ∀ j l b c, Commute (X j l) (S b c)) (n : ℕ) :
    weighted C ((T * X * S) ^ n) = weighted C (X ^ n) := by
  rw [adjoint_pow T S X hTS hST n]
  exact weighted_adjoint_of_twist C T S U _ htwist hRev (commute_entry_powers X S hComm n)

omit [DecidableEq I] in
/-- Scalar-weighted traces commute with a change of coefficient algebra. -/
theorem weighted_map {B : Type*} [Semiring B] [Algebra K B] (f : A →ₐ[K] B)
    (C : Matrix I I K) (X : Matrix I I A) :
    f (weighted C X) = weighted C (X.map f) := by
  simp only [weighted, map_sum, map_mul, AlgHom.commutes, Matrix.map_apply]

/-- Applying an antipode to `T S = 1` reverses the order of the factors in
each coefficient. This is the inverse identity used in the adjoint trace. -/
theorem antipode_reverse_inverse (σ : A →ₐ[K] Aᵐᵒᵖ) (T S : Matrix I I A)
    (hTS : T * S = 1) (j l : I) :
    (∑ i, antipodeMap σ (S i j) * antipodeMap σ (T l i)) = if j = l then 1 else 0 := by
  have h := congrArg (fun M : Matrix I I A => antipodeMap σ (M l j)) hTS
  have hone : antipodeMap σ (1 : A) = 1 := by
    change MulOpposite.unop (σ 1) = 1
    rw [map_one, MulOpposite.unop_one]
  simpa only [Matrix.mul_apply, Matrix.one_apply, map_sum, antipodeMap_mul, apply_ite, hone, map_zero,
    eq_comm (a := l) (b := j)] using h

end QuantumCharacteristicIdentities.Trace

namespace QuantumCharacteristicIdentities.Adjoint

open scoped BigOperators TensorProduct

private theorem conjugate_reflection_word {M : Type*} [Monoid M] (R X T₁ T₂ S₁ S₂ : M)
    (hT₁S₁ : T₁ * S₁ = 1) (hS₁T₁ : S₁ * T₁ = 1)
    (hT₂S₂ : T₂ * S₂ = 1) (hS₂T₂ : S₂ * T₂ = 1)
    (hRT : Commute R (T₁ * T₂)) (hT₂X : Commute T₂ X) (hS₂X : Commute S₂ X)
    (hX : R * X * R * X = X * R * X * R) :
    R * (T₁ * X * S₁) * R * (T₁ * X * S₁) = (T₁ * X * S₁) * R * (T₁ * X * S₁) * R := by
  let u : Mˣ := ⟨T₁ * T₂, S₂ * S₁,
    by rw [mul_assoc T₁, ← mul_assoc T₂, hT₂S₂, one_mul, hT₁S₁],
    by rw [mul_assoc S₂, ← mul_assoc S₁, hS₁T₁, one_mul, hS₂T₂]⟩
  have hRS : Commute R (S₂ * S₁) := (show Commute R (↑u : M) from hRT).units_inv_right
  have hCross : S₁ * R * T₁ = T₂ * R * S₂ := by
    have h := congrArg (fun A : M => S₁ * A * S₂) hRT.eq
    calc
      S₁ * R * T₁ = S₁ * (R * (T₁ * T₂)) * S₂ := by
        simp only [mul_assoc, hT₂S₂, mul_one]
      _ = S₁ * ((T₁ * T₂) * R) * S₂ := h
      _ = (S₁ * T₁) * T₂ * R * S₂ := by simp only [mul_assoc]
      _ = T₂ * R * S₂ := by rw [hS₁T₁, one_mul]
  have hSquare : (T₁ * X * S₁) * R * (T₁ * X * S₁) = (T₁ * T₂) * (X * R * X) * (S₂ * S₁) := by
    calc
      _ = T₁ * X * (S₁ * R * T₁) * X * S₁ := by simp only [mul_assoc]
      _ = T₁ * X * (T₂ * R * S₂) * X * S₁ := by rw [hCross]
      _ = (T₁ * (X * T₂)) * R * (S₂ * X) * S₁ := by simp only [mul_assoc]
      _ = _ := by rw [← hT₂X.eq, hS₂X.eq]; simp only [mul_assoc]
  calc
    R * (T₁ * X * S₁) * R * (T₁ * X * S₁) = R * ((T₁ * X * S₁) * R * (T₁ * X * S₁)) := by
      simp only [mul_assoc]
    _ = (T₁ * T₂) * (R * X * R * X) * (S₂ * S₁) := by
      rw [hSquare, ← mul_assoc R, ← mul_assoc R, hRT.eq]; simp only [mul_assoc]
    _ = (T₁ * T₂) * (X * R * X * R) * (S₂ * S₁) := by rw [hX]
    _ = ((T₁ * T₂) * (X * R * X) * (S₂ * S₁)) * R := by
      simp only [mul_assoc, hRS.eq]
    _ = (T₁ * X * S₁) * R * (T₁ * X * S₁) * R := by rw [hSquare]

variable {K A I : Type*} [CommRing K] [Ring A] [Algebra K A] [Fintype I] [DecidableEq I]

private theorem commute_second_first (X Y : Matrix I I A) (h : ∀ i j k l, Commute (Y i j) (X k l)) :
    Commute (Trace.liftSecond Y) (Trace.liftFirst X) := by
  ext a b
  rw [RTT.liftSecond_mul_liftFirst_apply, ← RTT.pairMatrix_eq_liftFirst_mul_liftSecond,
    RTT.pairMatrix, (h _ _ _ _).eq]

/-- Adjunction by an invertible braided RTT matrix preserves the reflection equation
when the matrices come from commuting coefficient factors. -/
theorem satisfies_conjugate (R : Matrix (I × I) (I × I) K) (T S X : Matrix I I A)
    (hTS : T * S = 1) (hST : S * T = 1)
    (hRTT : RTT.Satisfies R T)
    (hTX : ∀ i j k l, Commute (T i j) (X k l))
    (hSX : ∀ i j k l, Commute (S i j) (X k l))
    (hX : Reflection.Satisfies R X) : Reflection.Satisfies R (T * X * S) := by
  unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight at hX ⊢
  simp only [show ∀ (Y Z : Matrix I I A), Reflection.firstLeg (Y * Z) =
    Reflection.firstLeg Y * Reflection.firstLeg Z from Trace.liftFirst_mul]
  have hRTT' : Commute (Reflection.scalarMatrix (A := A) R) (Trace.liftFirst T * Trace.liftSecond T) := by
    rw [← RTT.pairMatrix_eq_liftFirst_mul_liftSecond]
    exact hRTT
  refine conjugate_reflection_word _ _ _ _ _ _ ?_ ?_ ?_ ?_ hRTT'
    (commute_second_first X T hTX) (commute_second_first X S hSX) hX
  · rw [← show Reflection.firstLeg (T * S) = Reflection.firstLeg T * Reflection.firstLeg S
      from Trace.liftFirst_mul T S, hTS]
    exact Trace.liftFirst_one
  · rw [← show Reflection.firstLeg (S * T) = Reflection.firstLeg S * Reflection.firstLeg T
      from Trace.liftFirst_mul S T, hST]
    exact Trace.liftFirst_one
  · rw [← Trace.liftSecond_mul, hTS, Trace.liftSecond_one]
  · rw [← Trace.liftSecond_mul, hST, Trace.liftSecond_one]

section Coaction

open Algebra.TensorProduct

variable {H : Type*} [Ring H] [Algebra K H]

private theorem tensor_factors_commute {B : Type*} [Ring B] [Algebra K B] (x : H) (y : B) :
    Commute ((includeLeft : H →ₐ[K] H ⊗[K] B) x) ((includeRight : B →ₐ[K] H ⊗[K] B) y) := by
  change (x ⊗ₜ[K] (1 : B)) * ((1 : H) ⊗ₜ[K] y) = ((1 : H) ⊗ₜ[K] y) * (x ⊗ₜ[K] (1 : B))
  simp

/-- The images of the reflection equation generators under left adjoint conjugation. -/
def coactionMatrix (R : Matrix (I × I) (I × I) K) (T S : Matrix I I H) :
    Matrix I I (H ⊗[K] Reflection.Algebra R) :=
  let f : H →ₐ[K] H ⊗[K] Reflection.Algebra R := includeLeft
  let g : Reflection.Algebra R →ₐ[K] H ⊗[K] Reflection.Algebra R := includeRight
  T.map f * (Reflection.generators R).map g * S.map f

private theorem map_matrix_inverse {B : Type*} [Ring B] [Algebra K B] (f : H →ₐ[K] B)
    (X Y : Matrix I I H) (h : X * Y = 1) : X.map f * Y.map f = 1 := by
  rw [← Matrix.map_mul (f := f), h]
  ext i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem coactionMatrix_satisfies (R : Matrix (I × I) (I × I) K) (T S : Matrix I I H)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) :
    Reflection.Satisfies R (coactionMatrix R T S) := by
  let _ : Ring (Reflection.Algebra R) := inferInstance
  let _ : Algebra K (Reflection.Algebra R) := inferInstance
  unfold coactionMatrix
  let f : H →ₐ[K] H ⊗[K] Reflection.Algebra R := includeLeft
  let g : Reflection.Algebra R →ₐ[K] H ⊗[K] Reflection.Algebra R := includeRight
  refine satisfies_conjugate R (T.map f) (S.map f) ((Reflection.generators R).map g)
    (map_matrix_inverse f T S hTS) (map_matrix_inverse f S T hST) (hRTT.map f) ?_ ?_
    ((Reflection.generators_satisfy R).map g)
  · intro i j k l
    exact tensor_factors_commute (T i j) (Reflection.generators R k l)
  · intro i j k l
    exact tensor_factors_commute (S i j) (Reflection.generators R k l)

/-- The left adjoint algebra map of (2.6), using a braided RTT matrix and its inverse. -/
def leftCoaction (R : Matrix (I × I) (I × I) K) (T S : Matrix I I H)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) :
    Reflection.Algebra R →ₐ[K] H ⊗[K] Reflection.Algebra R :=
  Reflection.lift R (coactionMatrix R T S) (coactionMatrix_satisfies R T S hRTT hTS hST)

@[simp] theorem leftCoaction_generator (R : Matrix (I × I) (I × I) K) (T S : Matrix I I H)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) (i j : I) :
    leftCoaction R T S hRTT hTS hST (Reflection.generators R i j) = coactionMatrix R T S i j :=
  Reflection.lift_generators R _ _ i j

/-- The entry formula for the left adjoint map (2.6). -/
theorem leftCoaction_generator_tmul (R : Matrix (I × I) (I × I) K) (T S : Matrix I I H)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) (i j : I) :
    leftCoaction R T S hRTT hTS hST (Reflection.generators R i j) =
      ∑ k, ∑ l, (T i k * S l j) ⊗ₜ[K] Reflection.generators R k l := by
  let _ : Ring (Reflection.Algebra R) := inferInstance
  let _ : Algebra K (Reflection.Algebra R) := inferInstance
  rw [leftCoaction_generator, coactionMatrix]
  simp only [Matrix.mul_apply, Matrix.map_apply, includeLeft_apply, includeRight_apply,
    tmul_mul_tmul, mul_one, one_mul]
  calc
    _ = ∑ l, ∑ k, (T i k ⊗ₜ[K] Reflection.generators R k l) * (S l j ⊗ₜ[K] 1) :=
      Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
    _ = ∑ l, ∑ k, (T i k * S l j) ⊗ₜ[K] Reflection.generators R k l := by
      simp only [tmul_mul_tmul, mul_one]
    _ = _ := Finset.sum_comm

/-- The adjoint algebra map fixes all quantum trace powers when the trace
weight intertwines `T` with the square of the antipode. -/
theorem leftCoaction_weighted_power (R : Matrix (I × I) (I × I) K) (T S U : Matrix I I H)
    (C : Matrix I I K) (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1)
    (htwist : (Trace.mapScalar C : Matrix I I H) * T = U * Trace.mapScalar C)
    (hRev : ∀ j l, ∑ i, U i j * S l i = if j = l then 1 else 0) (n : ℕ) :
    leftCoaction R T S hRTT hTS hST (Trace.weighted C (Reflection.generators R ^ n)) =
      includeRight (Trace.weighted C (Reflection.generators R ^ n)) := by
  let _ : Ring (Reflection.Algebra R) := inferInstance
  let _ : Algebra K (Reflection.Algebra R) := inferInstance
  let f : Reflection.Algebra R →ₐ[K] H ⊗[K] Reflection.Algebra R := leftCoaction R T S hRTT hTS hST
  let g : Reflection.Algebra R →ₐ[K] H ⊗[K] Reflection.Algebra R := includeRight
  let e : H →ₐ[K] H ⊗[K] Reflection.Algebra R := includeLeft
  let L := Reflection.generators R
  have hL : L.map f = T.map e * L.map g * S.map e := by
    ext i j
    exact leftCoaction_generator R T S hRTT hTS hST i j
  have hTS' : T.map e * S.map e = 1 := map_matrix_inverse e T S hTS
  have hST' : S.map e * T.map e = 1 := map_matrix_inverse e S T hST
  have hmap : (Trace.mapScalar C : Matrix I I H).map e = Trace.mapScalar C := by
    ext i j
    simp [Trace.mapScalar, Matrix.map_apply, AlgHom.commutes]
  have htwist' : (Trace.mapScalar C : Matrix I I (H ⊗[K] Reflection.Algebra R)) * T.map e =
      U.map e * Trace.mapScalar C := by
    have h := congrArg (fun X : Matrix I I H => X.map e) htwist
    simpa only [Matrix.map_mul (f := e), hmap] using h
  have hRev' (j l : I) : ∑ i, (U.map e) i j * (S.map e) l i = if j = l then 1 else 0 := by
    simpa only [Matrix.map_apply, map_sum, map_mul, apply_ite, map_one, map_zero] using congrArg e (hRev j l)
  have hcomm (j l b c : I) : Commute ((L.map g) j l) ((S.map e) b c) :=
    (tensor_factors_commute (S b c) (L j l)).symm
  change f (Trace.weighted C (L ^ n)) = g (Trace.weighted C (L ^ n))
  rw [Trace.weighted_map f, Trace.weighted_map g,
    show (L ^ n).map f = (L.map f) ^ n from map_pow f.mapMatrix L n,
    show (L ^ n).map g = (L.map g) ^ n from map_pow g.mapMatrix L n, hL]
  exact Trace.weighted_adjoint_pow_of_twist C (T.map e) (S.map e) (U.map e) (L.map g)
    hTS' hST' htwist' hRev' hcomm n

/-- For a matrix antipode, the inverse equation in the adjoint trace
follows by applying the anti-homomorphism entrywise. -/
theorem leftCoaction_weighted_power_antipode (R : Matrix (I × I) (I × I) K)
    (σ : H →ₐ[K] Hᵐᵒᵖ) (T : Matrix I I H) (C : Matrix I I K)
    (hRTT : RTT.Satisfies R T)
    (hTS : T * Trace.antipodeEntries σ T = 1)
    (hST : Trace.antipodeEntries σ T * T = 1)
    (htwist : (Trace.mapScalar C : Matrix I I H) * T =
      Trace.antipodeEntries σ (Trace.antipodeEntries σ T) * Trace.mapScalar C) (n : ℕ) :
    leftCoaction R T _ hRTT hTS hST (Trace.weighted C (Reflection.generators R ^ n)) =
      includeRight (Trace.weighted C (Reflection.generators R ^ n)) :=
  leftCoaction_weighted_power R T _ _ C hRTT hTS hST htwist
    (Trace.antipode_reverse_inverse σ T _ hTS) n

/-- The quantum traces of all powers are coinvariant for the adjoint map of
a closed braiding. The trace weight and its antipode-square relation both
come from the inverse partial transpose of the braiding. -/
theorem leftCoaction_weighted_power_closed (R inv : Matrix (I × I) (I × I) K)
    (σ : H →ₐ[K] Hᵐᵒᵖ) (T : Matrix I I H) (hRTT : RTT.Satisfies R T)
    (hTS : T * Trace.antipodeEntries σ T = 1) (hST : Trace.antipodeEntries σ T * T = 1)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1) (n : ℕ) :
    let C := Trace.weightOfInverse inv
    leftCoaction R T _ hRTT hTS hST (Trace.weighted C (Reflection.generators R ^ n)) =
      includeRight (Trace.weighted C (Reflection.generators R ^ n)) :=
  leftCoaction_weighted_power_antipode R σ T _ hRTT hTS hST
    (Trace.antipode_sq_mul_weight σ R inv T ((RTT.satisfies_iff_unbraided R T).mp hRTT)
      hTS hST hLeft hRight).symm n

end Coaction

section Minors

open Algebra.TensorProduct

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

/-- The explicit left adjoint algebra map fixes the Newton minors for the
closed trace in every degree through the rank. -/
theorem leftCoaction_minors_closed (R inv : Matrix (I × I) (I × I) F)
    (σ : B →ₐ[F] Bᵐᵒᵖ) (T : Matrix I I B) (hRTT : RTT.Satisfies R T)
    (hTS : T * Trace.antipodeEntries σ T = 1) (hST : Trace.antipodeEntries σ T * T = 1)
    (hLeft : inv * Trace.firstTransposeUnbraided R = 1)
    (hRight : Trace.firstTransposeUnbraided R * inv = 1)
    (q : F) (p : ℕ) (minor : ℕ → Reflection.Algebra R) (hzero : minor 0 = 1)
    (hweight : ∀ j, 0 < j → j ≤ p → newtonWeight q j ≠ 0)
    (hNewton : ∀ j, 0 < j → j ≤ p → QuantumNewton q
      (fun k => q • Trace.weighted (Trace.weightOfInverse inv) (Reflection.generators R ^ k)) minor j) :
    ∀ j, j ≤ p → leftCoaction R T _ hRTT hTS hST (minor j) = includeRight (minor j) := by
  refine minors_invariant_of_powers_invariant hzero (leftCoaction R T _ hRTT hTS hST)
    (includeRight : Reflection.Algebra R →ₐ[F] B ⊗[F] Reflection.Algebra R) hweight hNewton ?_
  intro k _ _
  simpa only [map_smul] using congrArg (fun x : B ⊗[F] Reflection.Algebra R => q • x)
    (leftCoaction_weighted_power_closed R inv σ T hRTT hTS hST hLeft hRight k)

/-- The standard minors in the normalizations of the two papers are fixed
by the left adjoint map of every standard RTT matrix with an antipode. -/
theorem leftCoaction_standardMinor (q : F) (hq : q ≠ 0) (n : ℕ)
    (σ : B →ₐ[F] Bᵐᵒᵖ) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) B)
    (hRTT : RTT.Satisfies (standardR q) T)
    (hTS : T * Trace.antipodeEntries σ T = 1) (hST : Trace.antipodeEntries σ T * T = 1)
    (hdiag : q + q⁻¹ ≠ 0) (hweight : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight q j ≠ 0)
    {j : ℕ} (hj : j ≤ n + 1) :
    let R := standardR (ι := Fin (n + 1)) q
    let L := Reflection.generators R
    let minor := standardMinor1995 q n (standardMatrixWord q n L)
    leftCoaction R T _ hRTT hTS hST (minor j) = includeRight (minor j) := by
  let R := standardR (ι := Fin (n + 1)) q
  let L := Reflection.generators R
  let W := standardRPartialTranspose (ι := Fin (n + 1)) q
  have hw := (Matrix.isUnit_iff_isUnit_det W).mp (standardR_closed (ι := Fin (n + 1)) q hq)
  refine leftCoaction_minors_closed R W⁻¹ σ T hRTT hTS hST
    (Matrix.nonsing_inv_mul W hw) (Matrix.mul_nonsing_inv W hw) q (n + 1)
    (standardMinor1995 q n (standardMatrixWord q n L)) rfl hweight ?_ j hj
  intro i hi hin
  rw [standardMinor1995_eq]
  exact standardMatrixQuantumNewton1997 hq n L (Reflection.generators_satisfy R) hdiag hweight hi hin

end Minors

end QuantumCharacteristicIdentities.Adjoint
