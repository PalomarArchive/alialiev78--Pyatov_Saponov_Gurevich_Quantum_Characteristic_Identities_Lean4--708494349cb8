module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import QuantumCharacteristicIdentities.Newton
public import QuantumCharacteristicIdentities.Reflection
public import QuantumCharacteristicIdentities.Symmetrizer

/-!
# Weighted trace and its use in the reflection equation

The coefficient algebra is allowed to be noncommutative. All rearrangements
move only scalars from the base ring, or reorder finite sums.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K A I J : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- The quantum trace, with the scalar weight matrix written to the left. -/
def weighted [Fintype I] (C : Matrix I I K) (X : Matrix I I A) : A :=
  ∑ i, ∑ j, algebraMap K A (C i j) * X j i

/-- The weighted partial trace over the second matrix coordinate. -/
def partial₂ [Fintype J] (C : Matrix J J K)
    (M : Matrix (I × J) (I × J) A) : Matrix I I A :=
  fun a b => ∑ i, ∑ j, algebraMap K A (C i j) * M (a, j) (b, i)

/-- Tensor a matrix on the first coordinate with the identity on the second. -/
def liftFirst [DecidableEq J] (X : Matrix I I A) : Matrix (I × J) (I × J) A :=
  fun a b => if a.2 = b.2 then X a.1 b.1 else 0

/-- A coefficient on the diagonal of every matrix coordinate. -/
def scalarDiag [DecidableEq I] (z : A) : Matrix I I A :=
  fun a b => if a = b then z else 0

/-- Embed a matrix of base-ring entries into the coefficient algebra. -/
def mapScalar (C : Matrix I J K) : Matrix I J A :=
  C.map (algebraMap K A)

theorem scalar_left_trace_cyclic [Fintype I] (C : Matrix I I K) (X : Matrix I I A) :
    Matrix.trace (mapScalar C * X) = Matrix.trace (X * mapScalar C) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mapScalar, Matrix.map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (Algebra.commutes (C j i) (X i j))

theorem trace_mapScalar_mul [Fintype I] (C : Matrix I I K) (X : Matrix I I A) :
    Matrix.trace (mapScalar C * X) = weighted C X := rfl

theorem weighted_diagonal [Fintype I] [DecidableEq I] (d : I → K) (X : Matrix I I A) :
    weighted (Matrix.diagonal d) X = ∑ i, algebraMap K A (d i) * X i i := by
  simp [weighted, Matrix.diagonal, apply_ite, ite_mul]

theorem partial₂_diagonal [Fintype J] [DecidableEq J] (d : J → K)
    (M : Matrix (I × J) (I × J) A) (a b : I) :
    partial₂ (Matrix.diagonal d) M a b =
      ∑ i, algebraMap K A (d i) * M (a, i) (b, i) := by
  simp [partial₂, Matrix.diagonal, apply_ite, ite_mul]

theorem partial₂_liftFirst_mul [Fintype I] [Fintype J] [DecidableEq J]
    (C : Matrix J J K) (X : Matrix I I A) (M : Matrix (I × J) (I × J) A) :
    partial₂ C (liftFirst X * M) = X * partial₂ C M := by
  ext a b
  simp only [partial₂, Matrix.mul_apply, Fintype.sum_prod_type, liftFirst, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, ∑ k, algebraMap K A (C i k) * (X a j * M (j, k) (b, i)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, algebraMap K A (C i k) * (X a j * M (j, k) (b, i)) :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Algebra.commutes, mul_assoc]

theorem partial₂_mul_liftFirst [Fintype I] [Fintype J] [DecidableEq J]
    (C : Matrix J J K) (X : Matrix I I A) (M : Matrix (I × J) (I × J) A) :
    partial₂ C (M * liftFirst X) = partial₂ C M * X := by
  ext a b
  simp only [partial₂, Matrix.mul_apply, Fintype.sum_prod_type, liftFirst, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  calc
    _ = ∑ i, ∑ j, ∑ k, algebraMap K A (C i k) * (M (a, k) (j, i) * X j b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem liftFirst_mul [Fintype I] [Fintype J] [DecidableEq J]
    (X Y : Matrix I I A) :
    (liftFirst (X * Y) : Matrix (I × J) (I × J) A) = liftFirst X * liftFirst Y := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftFirst, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split <;> simp [*, mul_zero]

theorem liftFirst_one [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    (liftFirst (1 : Matrix I I A) : Matrix (I × J) (I × J) A) = 1 := by
  ext a b
  simp only [liftFirst, Matrix.one_apply, Prod.ext_iff]
  split <;> simp [*]

theorem liftFirst_pow [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I I A) (k : ℕ) :
    (liftFirst (X ^ k) : Matrix (I × J) (I × J) A) = (liftFirst X) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, liftFirst_one]
  | succ k ih => rw [pow_succ, pow_succ, liftFirst_mul, ih]

theorem scalarDiag_commute_entry [Fintype I] [DecidableEq I] {z : A}
    {X : Matrix I I A} (h : scalarDiag z * X = X * scalarDiag z) (a b : I) :
    z * X a b = X a b * z := by
  have hi := congrArg (fun M : Matrix I I A => M a b) h
  simpa [Matrix.mul_apply, scalarDiag, ite_mul, mul_ite] using hi

private theorem pow_mul_intertwine {M : Type*} [Monoid M] {x a b : M}
    (h : a * x = x * b) (k : ℕ) : a ^ k * x = x * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, pow_succ']

private theorem conjugate_pow {M : Type*} [Monoid M] {u v x : M}
    (h : v * u = 1) (h' : u * v = 1) (k : ℕ) :
    (u * x * v) ^ k = u * x ^ k * v := by
  induction k with
  | zero => simpa using h'.symm
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    calc
      u * x ^ k * v * (u * x * v) = u * x ^ k * (v * u) * x * v := by
        simp only [mul_assoc]
      _ = u * (x ^ k * x) * v := by simp only [h, mul_one, mul_assoc]

/-- Reflection equation plus the two partial trace conjugations (2.14)
imply centrality of the trace of every power relative to the entries of L.
This is a statement over an arbitrary coefficient algebra. -/
theorem weighted_power_commutes [Fintype I] [DecidableEq I]
    (C : Matrix I I K) (L : Matrix I I A) (R S : Matrix (I × I) (I × I) A)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hre : R * liftFirst L * R * liftFirst L = liftFirst L * R * liftFirst L * R)
    (ht₁ : ∀ X : Matrix I I A, partial₂ C (R * liftFirst X * S) = scalarDiag (weighted C X))
    (ht₂ : ∀ X : Matrix I I A, partial₂ C (S * liftFirst X * R) = scalarDiag (weighted C X))
    (k : ℕ) (a b : I) :
    weighted C (L ^ k) * L a b = L a b * weighted C (L ^ k) := by
  let l : Matrix (I × I) (I × I) A := liftFirst L
  have h₀ : S * l * R * l = l * (R * l * S) := by
    have h := congrArg (fun X : Matrix (I × I) (I × I) A => S * X * S) hre
    change S * (R * l * R * l) * S = S * (l * R * l * R) * S at h
    calc
      S * l * R * l = S * (l * R * l * R) * S := by
        simp only [mul_assoc, hRS, mul_one]
      _ = S * (R * l * R * l) * S := h.symm
      _ = l * (R * l * S) := by
        simp only [← mul_assoc, hSR, one_mul]
  have h := pow_mul_intertwine h₀ k
  rw [conjugate_pow hRS hSR, conjugate_pow hSR hRS, show l ^ k = liftFirst (L ^ k) from
    (liftFirst_pow L k).symm] at h
  have h' := congrArg (partial₂ C) h
  change partial₂ C (S * liftFirst (L ^ k) * R * liftFirst L) =
    partial₂ C (liftFirst L * (R * liftFirst (L ^ k) * S)) at h'
  rw [partial₂_mul_liftFirst, partial₂_liftFirst_mul, ht₂, ht₁] at h'
  exact scalarDiag_commute_entry h' a b


/-- First partial transpose of the unbraided matrix `P R` from the closedness
condition of the 1997 article. The order of the indices is chosen so that
`(firstTransposeUnbraided R) (b,a) (j,i) = R (a,j) (b,i)`. -/
def firstTransposeUnbraided (R : Matrix (I × I) (I × I) K) :
    Matrix (I × I) (I × I) K :=
  fun a b => R (a.2, b.1) (a.1, b.2)

/-- Contraction of the inverse partial transpose as in (2.9). -/
def weightOfInverse [Fintype I] (inv : Matrix (I × I) (I × I) K) : Matrix I I K :=
  fun a b => ∑ k, inv (b, a) (k, k)

theorem partial₂_R_eq_one_of_closed [Fintype I] [DecidableEq I]
    (R inv : Matrix (I × I) (I × I) K)
    (h : firstTransposeUnbraided R * inv = 1) :
    partial₂ (weightOfInverse inv) (mapScalar R : Matrix (I × I) (I × I) A) = 1 := by
  ext a b
  have point (k : I) := congrArg (fun M : Matrix (I × I) (I × I) K => M (b, a) (k, k)) h
  simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    firstTransposeUnbraided] at point
  have total := congrArg (fun z : I → K => ∑ k, z k) (funext point)
  have balance : (∑ i, ∑ j, (∑ k, inv (j, i) (k, k)) * R (a, j) (b, i)) =
    if a = b then (1 : K) else 0 := by
    simp only [Finset.sum_mul]
    calc
      _ = ∑ i, ∑ k, ∑ j, inv (j, i) (k, k) * R (a, j) (b, i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, inv (j, i) (k, k) * R (a, j) (b, i) :=
        Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, R (a, j) (b, i) * inv (j, i) (k, k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [mul_comm]
        exact Finset.sum_comm
      _ = ∑ k, if (b, a) = (k, k) then (1 : K) else 0 := total
      _ = _ := by
        by_cases hab : a = b
        · subst b
          simp [Prod.ext_iff]
        · have impossible (k : I) : (b, a) ≠ (k, k) := by
            intro hk
            exact hab ((congrArg Prod.snd hk).trans (congrArg Prod.fst hk).symm)
          simp [impossible, hab]
  change (∑ i, ∑ j, algebraMap K A (∑ k, inv (j, i) (k, k)) *
    algebraMap K A (R (a, j) (b, i))) = (1 : Matrix I I A) a b
  simpa only [Matrix.one_apply, map_sum (algebraMap K A), map_mul,
    apply_ite, map_one, map_zero] using congrArg (algebraMap K A) balance

/-- Partial contraction of a rank-one tensor `u * v` over the second index. -/
def topWeight [Fintype J] (u v : I × J → K) : Matrix I I K :=
  fun a b => ∑ j, u (a, j) * v (b, j)

theorem trace_topWeight [Fintype I] [Fintype J] (u v : I × J → K)
    (h : ∑ t, v t * u t = 1) : Matrix.trace (topWeight u v) = 1 := by
  simpa [Matrix.trace, topWeight, Fintype.sum_prod_type, mul_comm] using h

/-- Row tensor, with scalar entries embedded into the coefficient algebra. -/
def scalarRow (v : I → K) : Matrix Unit I A :=
  fun _ j => algebraMap K A (v j)

/-- Column tensor, with scalar entries embedded into the coefficient algebra. -/
def scalarColumn (u : I → K) : Matrix I Unit A :=
  fun i _ => algebraMap K A (u i)

theorem scalar_row_column_eq_one [Fintype I] (u v : I → K)
    (h : ∑ i, v i * u i = 1) :
    (scalarRow v * scalarColumn u : Matrix Unit Unit A) = 1 := by
  ext a b
  cases a
  cases b
  simpa [Matrix.mul_apply, scalarRow, scalarColumn] using congrArg (algebraMap K A) h

theorem weighted_scale [Fintype I] (c : K) (C : Matrix I I K) (X : Matrix I I A) :
    weighted (c • C) X = algebraMap K A c * weighted C X := by
  simp [weighted, Finset.mul_sum, mul_assoc]

theorem scalar_row_liftFirst_column [Fintype I] [Fintype J] [DecidableEq J]
    (u v : I × J → K) (X : Matrix I I A) :
    (scalarRow v * liftFirst X * scalarColumn u : Matrix Unit Unit A) () () = weighted (topWeight u v) X := by
  simp only [Matrix.mul_apply, scalarRow, scalarColumn, liftFirst, Fintype.sum_prod_type,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    weighted, topWeight, map_sum, Finset.sum_mul, map_mul]
  calc
    _ = ∑ i, ∑ k, ∑ j, algebraMap K A (v (j, k)) * (X j i * algebraMap K A (u (i, k))) := by
      simp only [mul_assoc]
    _ = ∑ i, ∑ j, ∑ k, algebraMap K A (v (j, k)) * (X j i * algebraMap K A (u (i, k))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [← Algebra.commutes, ← mul_assoc, ← map_mul, mul_comm (v (j, k)) (u (i, k)), map_mul]

/-- The left contraction in (2.26) from the compressed symmetrizer identity
and the tensor expression (2.23) for the trace weight. -/
theorem symmetrizer_row_contraction [Fintype I] [Fintype J] [DecidableEq J]
    (u v : I × J → K) (X : Matrix I I A) (S : Matrix (I × J) (I × J) A)
    (q γ : K) (hvu : ∑ i, v i * u i = 1)
    (hS : (scalarColumn u * scalarRow v) * S =
      (q * γ) • ((scalarColumn u * scalarRow v) * liftFirst X *
        (scalarColumn u * scalarRow v)))
    (b : I × J) :
    (scalarRow v * S : Matrix Unit (I × J) A) () b =
      (algebraMap K A q * weighted (γ • topWeight u v) X) * algebraMap K A (v b) := by
  let U : Matrix (I × J) Unit A := scalarColumn u
  let V : Matrix Unit (I × J) A := scalarRow v
  have hVU : V * U = 1 := scalar_row_column_eq_one u v hvu
  change (U * V) * S = (q * γ) • ((U * V) * liftFirst X * (U * V)) at hS
  have eq : (V * S) = (q * γ) • ((V * liftFirst X * U) * V) := by
    calc
      _ = (V * U) * V * S := by rw [hVU, Matrix.one_mul]
      _ = V * ((U * V) * S) := by simp only [Matrix.mul_assoc]
      _ = (q * γ) • (V * ((U * V) * liftFirst X * (U * V))) :=
        (congrArg (V * ·) hS).trans (Matrix.mul_smul _ _ _)
      _ = (q * γ) • ((V * U) * V * liftFirst X * U * V) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVU, Matrix.one_mul]
  have point := congrArg (fun M : Matrix Unit (I × J) A => M () b) eq
  change (V * S) () b = (q * γ) • ((V * liftFirst X * U * V : Matrix Unit (I × J) A) () b) at point
  have endCol : (V * liftFirst X * U * V : Matrix Unit (I × J) A) () b =
    (V * liftFirst X * U : Matrix Unit Unit A) () () * V () b := by
    simp [Matrix.mul_apply]
  rw [endCol, show (V * liftFirst X * U : Matrix Unit Unit A) () () = weighted (topWeight u v) X
    from scalar_row_liftFirst_column u v X] at point
  simpa [V, scalarRow, Algebra.smul_def, weighted_scale, mul_assoc] using point


/-- The right contraction in (2.26), obtained by multiplying the
compressed symmetrizer identity by the normalized column tensor. -/
theorem symmetrizer_column_contraction [Fintype I] [Fintype J] [DecidableEq J]
    (u v : I × J → K) (X : Matrix I I A) (S : Matrix (I × J) (I × J) A)
    (q γ : K) (hvu : ∑ i, v i * u i = 1)
    (hS : S * (scalarColumn u * scalarRow v) =
      (q * γ) • ((scalarColumn u * scalarRow v) * liftFirst X *
        (scalarColumn u * scalarRow v)))
    (a : I × J) :
    (S * scalarColumn u : Matrix (I × J) Unit A) a () =
      algebraMap K A (u a) * (algebraMap K A q * weighted (γ • topWeight u v) X) := by
  let U : Matrix (I × J) Unit A := scalarColumn u
  let V : Matrix Unit (I × J) A := scalarRow v
  have hVU : V * U = 1 := scalar_row_column_eq_one u v hvu
  change S * (U * V) = (q * γ) • ((U * V) * liftFirst X * (U * V)) at hS
  have eq : (S * U) = (q * γ) • (U * (V * liftFirst X * U)) := by
    calc
      _ = S * U * (V * U) := by rw [hVU, Matrix.mul_one]
      _ = (S * (U * V)) * U := by simp only [Matrix.mul_assoc]
      _ = (q * γ) • (((U * V) * liftFirst X * (U * V)) * U) :=
        (congrArg (· * U) hS).trans (Matrix.smul_mul _ _ _)
      _ = (q * γ) • ((U * (V * liftFirst X * U)) * (V * U) : Matrix (I × J) Unit A) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVU, Matrix.mul_one]
  have point := congrArg (fun M : Matrix (I × J) Unit A => M a ()) eq
  change (S * U) a () = (q * γ) • ((U * (V * liftFirst X * U) : Matrix (I × J) Unit A) a ()) at point
  have firstEntry : (U * (V * liftFirst X * U) : Matrix (I × J) Unit A) a () =
    U a () * (V * liftFirst X * U : Matrix Unit Unit A) () () := by
    simp [Matrix.mul_apply]
  rw [firstEntry, show (V * liftFirst X * U : Matrix Unit Unit A) () () = weighted (topWeight u v) X
    from scalar_row_liftFirst_column u v X] at point
  simp only [U, scalarColumn, Algebra.smul_def, map_mul] at point
  rw [weighted_scale]
  exact point.trans (by
    simp only [← mul_assoc, ← map_mul]
    rw [mul_comm (q * γ) (u a), mul_assoc (u a) q γ])

section SymmetrizerContractions

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Both contractions of (2.26), with the weight supplied by (2.23).
The common eigenrelations and commutation with the antisymmetric projector
give the required compression of the symmetrizer (2.25). -/
theorem symmetrize_tensor_contractions (q : F) (hq : q ≠ 0) (p : ℕ) (hp : 0 < p)
    (r : ℕ → Matrix (I × J) (I × J) B) (u v : I × J → F) (X : Matrix I I B)
    (hvu : ∑ i, v i * u i = 1)
    (hleft : ∀ i, i + 1 < p →
      (scalarColumn u * scalarRow v : Matrix (I × J) (I × J) B) * r i =
        (-q⁻¹ : F) • (scalarColumn u * scalarRow v))
    (hright : ∀ i, i + 1 < p →
      r i * (scalarColumn u * scalarRow v : Matrix (I × J) (I × J) B) =
        (-q⁻¹ : F) • (scalarColumn u * scalarRow v))
    (hcomm : Commute (Hecke.symmetrize r (liftFirst X) p)
      (scalarColumn u * scalarRow v : Matrix (I × J) (I × J) B)) :
    let S := Hecke.symmetrize r (liftFirst X) p
    let C := (qInteger q p / q ^ p) • topWeight u v
    (∀ b, (scalarRow v * S : Matrix Unit (I × J) B) () b =
      (algebraMap F B q * weighted C X) * algebraMap F B (v b)) ∧
    (∀ a, (S * scalarColumn u : Matrix (I × J) Unit B) a () =
      algebraMap F B (u a) * (algebraMap F B q * weighted C X)) := by
  let P : Matrix (I × J) (I × J) B := scalarColumn u * scalarRow v
  let S := Hecke.symmetrize r (liftFirst X) p
  let γ := qInteger q p / q ^ p
  have hVU : (scalarRow v * scalarColumn u : Matrix Unit Unit B) = 1 :=
    scalar_row_column_eq_one u v hvu
  have hP : P * P = P := by
    change (scalarColumn u * scalarRow v) * (scalarColumn u * scalarRow v) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (scalarRow v), hVU, Matrix.one_mul]
  have hqγ : q * γ = newtonWeight q p := by
    have hp' : p - 1 + 1 = p := by omega
    dsimp only [γ]
    rw [newtonWeight_eq_qInteger_div q hq, ← mul_div_assoc, mul_comm q,
      show q ^ p = q ^ (p - 1) * q by rw [← pow_succ, hp']]
    exact mul_div_mul_right _ _ hq
  have hcompress : P * S * P = (q * γ) • (P * liftFirst X * P) := by
    rw [hqγ]
    simpa only [pow_two, neg_mul_neg, newtonWeight] using
      Hecke.symmetrize_compress r (liftFirst X) P (-q⁻¹ : F) p hleft hright
  have hPS : P * S = (q * γ) • (P * liftFirst X * P) := by
    calc
      P * S = (P * P) * S := by rw [hP]
      _ = P * (P * S) := mul_assoc _ _ _
      _ = P * (S * P) := congrArg (P * ·) hcomm.eq.symm
      _ = P * S * P := (mul_assoc _ _ _).symm
      _ = _ := hcompress
  exact ⟨symmetrizer_row_contraction u v X S q γ hvu hPS,
    symmetrizer_column_contraction u v X S q γ hvu (hcomm.eq.trans hPS)⟩

end SymmetrizerContractions

/-- Additive form of the weighted trace. -/
def weightedAddHom [Fintype I] (C : Matrix I I K) : Matrix I I A →+ A where
  toFun := weighted C
  map_zero' := by simp [weighted]
  map_add' X Y := by simp [weighted, mul_add, Finset.sum_add_distrib]

theorem weighted_mul_scalarDiag [Fintype I] [DecidableEq I]
    (C : Matrix I I K) (X : Matrix I I A) (a : A) :
    weighted C (X * scalarDiag a) = weighted C X * a := by
  simp only [weighted, scalarDiag, Matrix.mul_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, mul_assoc]


section ThreeLegs

variable [Fintype I] [DecidableEq I]

/-- Pair operator on the first two coordinates of a right-associated triple. -/
def firstPair (M : Matrix (I × I) (I × I) A) :
    Matrix (I × I × I) (I × I × I) A :=
  (liftFirst M).submatrix (Equiv.prodAssoc I I I).symm (Equiv.prodAssoc I I I).symm

/-- Pair operator on the last two coordinates of a right-associated triple. -/
def lastPair (M : Matrix (I × I) (I × I) A) :
    Matrix (I × I × I) (I × I × I) A :=
  fun a b => if a.1 = b.1 then M a.2 b.2 else 0

/-- Weighted trace over the last leg of a triple. -/
def lastPartial (C : Matrix I I K) (M : Matrix (I × I × I) (I × I × I) A) :
    Matrix (I × I) (I × I) A :=
  partial₂ C (M.submatrix (Equiv.prodAssoc I I I) (Equiv.prodAssoc I I I))

/-- Block obtained by fixing both first-leg indices. -/
def block {J : Type*} (M : Matrix (I × J) (I × J) A) (a b : I) : Matrix J J A :=
  fun x y => M (a, x) (b, y)

theorem firstPair_mul (X Y : Matrix (I × I) (I × I) A) :
    firstPair (X * Y) = firstPair X * firstPair Y := by
  simp only [firstPair, Matrix.submatrix_mul_equiv, liftFirst_mul]

theorem firstPair_one : firstPair (1 : Matrix (I × I) (I × I) A) = 1 := by
  simp [firstPair, liftFirst_one]

omit [Fintype I] in
theorem block_firstPair (R : Matrix (I × I) (I × I) A) (a b : I) :
    block (firstPair R) a b = liftFirst (block R a b) := rfl

theorem block_lastPair_mul (R : Matrix (I × I) (I × I) A)
    (M : Matrix (I × I × I) (I × I × I) A) (a b : I) :
    block (lastPair R * M) a b = R * block M a b := by
  ext i j
  simp only [block, Matrix.mul_apply, lastPair, ite_mul, zero_mul, Fintype.sum_prod_type]
  calc
    _ = ∑ t, if a = t then ∑ k : I × I, R i k * M (t, k) (b, j) else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases e : a = t <;> simp [e, Fintype.sum_prod_type]
    _ = _ := by simp [Fintype.sum_prod_type]

theorem block_mul_lastPair (R : Matrix (I × I) (I × I) A)
    (M : Matrix (I × I × I) (I × I × I) A) (a b : I) :
    block (M * lastPair R) a b = block M a b * R := by
  ext i j
  simp only [block, Matrix.mul_apply, lastPair, mul_ite, mul_zero, Fintype.sum_prod_type]
  calc
    _ = ∑ t, if t = b then ∑ k : I × I, M (a, i) (t, k) * R k j else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases e : t = b <;> simp [e, Fintype.sum_prod_type]
    _ = _ := by simp [Fintype.sum_prod_type]

theorem lastPartial_firstPair_mul (C : Matrix I I K) (X : Matrix (I × I) (I × I) A)
    (M : Matrix (I × I × I) (I × I × I) A) :
    lastPartial C (firstPair X * M) = X * lastPartial C M := by
  unfold lastPartial firstPair
  rw [Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc I I I).bijective]
  change partial₂ C (liftFirst X * M.submatrix (Equiv.prodAssoc I I I) (Equiv.prodAssoc I I I)) = _
  rw [partial₂_liftFirst_mul]

theorem lastPartial_mul_firstPair (C : Matrix I I K) (X : Matrix (I × I) (I × I) A)
    (M : Matrix (I × I × I) (I × I × I) A) :
    lastPartial C (M * firstPair X) = lastPartial C M * X := by
  unfold lastPartial firstPair
  rw [Matrix.submatrix_mul _ _ _ _ _ (Equiv.prodAssoc I I I).bijective]
  change partial₂ C (M.submatrix (Equiv.prodAssoc I I I) (Equiv.prodAssoc I I I) * liftFirst X) = _
  rw [partial₂_mul_liftFirst]

theorem lastPartial_lastPair (C : Matrix I I K) (X : Matrix (I × I) (I × I) A)
    (h : partial₂ C X = 1) :
    lastPartial C (lastPair X) = 1 := by
  ext a b
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  by_cases e : a = b
  · subst b
    have hi := congrArg (fun M : Matrix I I A => M i j) h
    simpa [lastPartial, lastPair, partial₂, Matrix.one_apply, Prod.ext_iff] using hi
  · simp [lastPartial, lastPair, partial₂, Prod.ext_iff, e]

/-- Yang–Baxter gives the conjugation trace on the blocks of the braiding.
The closedness argument is used separately to show these blocks span. -/
theorem block_conjugation_trace (C : Matrix I I K) (R S : Matrix (I × I) (I × I) A)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (hmarkov : partial₂ C R = 1) (a b : I) :
    partial₂ C (R * liftFirst (block R a b) * S) = scalarDiag (weighted C (block R a b)) := by
  have hlast : lastPair R * lastPair S = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    change block (lastPair R * lastPair S) i j a b = _
    rw [block_lastPair_mul]
    by_cases h : i = j
    · have hb : block (lastPair S) i j = S := by ext; simp [block, lastPair, h]
      rw [hb, hRS]
      simp [Matrix.one_apply, Prod.ext_iff, h]
    · have hb : block (lastPair S) i j = 0 := by ext; simp [block, lastPair, h]
      simp [hb, h, Prod.ext_iff]
  have hfirst : firstPair S * firstPair R = 1 := by rw [← firstPair_mul, hSR, firstPair_one]
  have hx : lastPair R * firstPair R * lastPair S = firstPair S * lastPair R * firstPair R := by
    have h := congrArg
      (fun M : Matrix (I × I × I) (I × I × I) A => firstPair S * M * lastPair S) hBraid
    simp only [mul_assoc, hlast, mul_one] at h
    calc
      lastPair R * firstPair R * lastPair S =
        firstPair S * (firstPair R * (lastPair R * (firstPair R * lastPair S))) := by
          rw [← mul_assoc (firstPair S), hfirst, one_mul, mul_assoc]
      _ = firstPair S * (lastPair R * firstPair R) := h
      _ = _ := by rw [mul_assoc]
  have eq := congrArg (lastPartial C) hx
  rw [lastPartial_mul_firstPair, lastPartial_firstPair_mul, lastPartial_lastPair _ _ hmarkov,
    mul_one, hSR] at eq
  ext i j
  have e := congrArg (fun M : Matrix (I × I) (I × I) A => M (a, i) (b, j)) eq
  change partial₂ C (block (lastPair R * firstPair R * lastPair S) a b) i j =
    (1 : Matrix (I × I) (I × I) A) (a, i) (b, j) at e
  rw [block_mul_lastPair, block_lastPair_mul, block_firstPair] at e
  have markovEntry := congrArg (fun M : Matrix I I A => M a b) hmarkov
  change weighted C (block R a b) = (1 : Matrix I I A) a b at markovEntry
  rw [scalarDiag, markovEntry]
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simpa [Matrix.one_apply, Prod.ext_iff, hab, hij] using e

end ThreeLegs


section ClosedConjugation

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem mapScalar_mul (R S : Matrix I I K) :
    (mapScalar (R * S) : Matrix I I A) = mapScalar R * mapScalar S :=
  Matrix.map_mul (f := algebraMap K A)

omit [Fintype I] in
theorem mapScalar_one : (mapScalar (1 : Matrix I I K) : Matrix I I A) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [mapScalar, Matrix.one_apply, h]

/-- Left multiplication of every matrix entry by a coefficient. -/
def scaleEntries {i j : Type*} (a : A) (M : Matrix i j A) : Matrix i j A :=
  fun i j => a * M i j

theorem scaleEntries_mul {i j l : Type*} [Fintype j] (a : A)
    (M : Matrix i j A) (N : Matrix j l A) :
    scaleEntries a M * N = scaleEntries a (M * N) := by
  ext
  simp [Matrix.mul_apply, scaleEntries, Finset.mul_sum, mul_assoc]

omit [DecidableEq I] in
theorem mapScalar_mul_scaleEntries {i j l : Type*} [Fintype j] (a : A)
    (M : Matrix i j K) (N : Matrix j l A) :
    mapScalar M * scaleEntries a N = scaleEntries a (mapScalar M * N) := by
  ext i k
  simp only [Matrix.mul_apply, scaleEntries, Finset.mul_sum, mapScalar, Matrix.map_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, Algebra.commutes, mul_assoc]

omit [Fintype I] in
theorem liftFirst_scaleEntries (a : A) (M : Matrix I I A) :
    (liftFirst (scaleEntries a M) : Matrix (I × I) (I × I) A) =
      scaleEntries a (liftFirst M) := by
  ext ⟨i, a₁⟩ ⟨j, b₁⟩
  by_cases h : a₁ = b₁ <;> simp [liftFirst, scaleEntries, h]

omit [DecidableEq I] in
theorem partial₂_scaleEntries (C : Matrix I I K) (a : A) (M : Matrix (I × I) (I × I) A) :
    partial₂ C (scaleEntries a M) = scaleEntries a (partial₂ C M) := by
  ext i j
  simp only [partial₂, scaleEntries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, Algebra.commutes, mul_assoc]

omit [DecidableEq I] in
theorem weighted_scaleEntries (C : Matrix I I K) (a : A) (X : Matrix I I A) :
    weighted C (scaleEntries a X) = a * weighted C X := by
  simp only [weighted, scaleEntries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, Algebra.commutes, mul_assoc]

omit [Fintype I] in
theorem scalarDiag_scaleEntries (a b : A) :
    (scalarDiag (a * b) : Matrix I I A) = scaleEntries a (scalarDiag b) := by
  ext i j
  by_cases h : i = j <;> simp [scalarDiag, scaleEntries, h]

omit [Fintype I] in
theorem liftFirst_zero : (liftFirst (0 : Matrix I I A) : Matrix (I × I) (I × I) A) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [liftFirst]

omit [Fintype I] in
theorem liftFirst_add (M N : Matrix I I A) :
    (liftFirst (M + N) : Matrix (I × I) (I × I) A) = liftFirst M + liftFirst N := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : a = b <;> simp [liftFirst, h]

omit [DecidableEq I] in
theorem partial₂_zero (C : Matrix I I K) :
    partial₂ C (0 : Matrix (I × I) (I × I) A) = 0 := by
  ext i j
  simp [partial₂]

omit [DecidableEq I] in
theorem partial₂_add (C : Matrix I I K) (M N : Matrix (I × I) (I × I) A) :
    partial₂ C (M + N) = partial₂ C M + partial₂ C N := by
  ext i j
  simp [partial₂, mul_add, Finset.sum_add_distrib]

/-- The left side of the conjugation identity as an additive map. -/
def conjugationTrace (C : Matrix I I K) (R S : Matrix (I × I) (I × I) K) :
    Matrix I I A →+ Matrix I I A where
  toFun X := partial₂ C (mapScalar R * liftFirst X * mapScalar S)
  map_zero' := by rw [liftFirst_zero, mul_zero, zero_mul, partial₂_zero]
  map_add' X Y := by rw [liftFirst_add, Matrix.mul_add, Matrix.add_mul, partial₂_add]

/-- The scalar diagonal on the right side of the conjugation identity. -/
def traceDiagonal (C : Matrix I I K) : Matrix I I A →+ Matrix I I A where
  toFun X := scalarDiag (weighted C X)
  map_zero' := by
    ext a b
    simp [scalarDiag, weighted]
  map_add' X Y := by
    ext a b
    by_cases h : a = b <;> simp [scalarDiag, h, weighted, mul_add, Finset.sum_add_distrib]

theorem conjugationTrace_scaleEntries (C : Matrix I I K) (R S : Matrix (I × I) (I × I) K)
    (a : A) (X : Matrix I I A) :
    conjugationTrace C R S (scaleEntries a X) =
      scaleEntries a (conjugationTrace C R S X) := by
  change partial₂ C (mapScalar R * liftFirst (scaleEntries a X) * mapScalar S) =
    scaleEntries a (partial₂ C (mapScalar R * liftFirst X * mapScalar S))
  rw [liftFirst_scaleEntries, mapScalar_mul_scaleEntries, scaleEntries_mul, partial₂_scaleEntries]

theorem traceDiagonal_scaleEntries (C : Matrix I I K) (a : A) (X : Matrix I I A) :
    traceDiagonal C (scaleEntries a X) = scaleEntries a (traceDiagonal C X) := by
  change scalarDiag (weighted C (scaleEntries a X)) = scaleEntries a (scalarDiag (weighted C X))
  rw [weighted_scaleEntries, scalarDiag_scaleEntries]

/-- The pair blocks form a coefficient system because their flattened rows,
with row indices exchanged, form the invertible partial transpose. -/
theorem expand_by_blocks_of_closed (R inv : Matrix (I × I) (I × I) K)
    (hInv : inv * firstTransposeUnbraided R = 1) (X : Matrix I I A) :
    ∃ coeff : I × I → A, X = ∑ p, scaleEntries (coeff p) (block (mapScalar R) p.2 p.1) := by
  let row : Matrix Unit (I × I) A := fun _ j => X j.1 j.2
  let weightedRow := row * (mapScalar inv : Matrix (I × I) (I × I) A)
  let coeff := fun p => weightedRow () p
  refine ⟨coeff, ?_⟩
  have h : weightedRow * (mapScalar (firstTransposeUnbraided R) : Matrix (I × I) (I × I) A) = row := by
    change row * mapScalar inv * mapScalar (firstTransposeUnbraided R) = row
    rw [Matrix.mul_assoc, ← mapScalar_mul, hInv, mapScalar_one, Matrix.mul_one]
  ext i j
  simpa [row, coeff, Matrix.mul_apply, Matrix.sum_apply, block, scaleEntries, mapScalar, firstTransposeUnbraided] using
    (congrArg (fun M : Matrix Unit (I × I) A => M () (i, j)) h).symm

/-- The forward equation in (2.14), proved from Yang–Baxter, closedness,
and the weighted partial trace of the braiding. -/
theorem conjugationTrace_eq_traceDiagonal_of_closed
    (C : Matrix I I K) (R S inv : Matrix (I × I) (I × I) K)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hInv : inv * firstTransposeUnbraided R = 1)
    (hBraid : firstPair (mapScalar R : Matrix (I × I) (I × I) A) *
      lastPair (mapScalar R) * firstPair (mapScalar R) =
      lastPair (mapScalar R) * firstPair (mapScalar R) * lastPair (mapScalar R))
    (hmarkov : partial₂ C (mapScalar R : Matrix (I × I) (I × I) A) = 1)
    (X : Matrix I I A) :
    conjugationTrace C R S X = traceDiagonal C X := by
  obtain ⟨coeff, hX⟩ := expand_by_blocks_of_closed R inv hInv X
  have hRS' : mapScalar R * mapScalar S = (1 : Matrix (I × I) (I × I) A) := by
    rw [← mapScalar_mul, hRS, mapScalar_one]
  have hSR' : mapScalar S * mapScalar R = (1 : Matrix (I × I) (I × I) A) := by
    rw [← mapScalar_mul, hSR, mapScalar_one]
  rw [hX, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [conjugationTrace_scaleEntries, traceDiagonal_scaleEntries]
  exact congrArg (scaleEntries (coeff p)) (block_conjugation_trace C (mapScalar R) (mapScalar S)
    hRS' hSR' hBraid hmarkov p.2 p.1)


/-- The Markov normalization determines the weight when the partial transpose
is invertible. Only its left inverse is used for uniqueness. -/
theorem weightOfInverse_eq_of_markov
    (R inv : Matrix (I × I) (I × I) K)
    (hInv : inv * firstTransposeUnbraided R = 1)
    (C : Matrix I I K) (hC : partial₂ C R = 1) :
    weightOfInverse inv = C := by
  let col : Matrix (I × I) Unit K := fun (j, i) _ => C i j
  let diag : Matrix (I × I) Unit K := fun (j, i) _ => if j = i then 1 else 0
  have eq : firstTransposeUnbraided R * col = diag := by
    ext ⟨b, a⟩ ⟨⟩
    have point := congrArg (fun M : Matrix I I K => M a b) hC
    change (∑ i, ∑ j, algebraMap K K (C i j) * R (a, j) (b, i)) =
      (1 : Matrix I I K) a b at point
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at point
    change (∑ t : I × I, R (a, t.1) (b, t.2) * C t.2 t.1) =
      if b = a then 1 else 0
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa [mul_comm, Matrix.one_apply, eq_comm] using point
  have eq' : inv * diag = col := by
    rw [← eq, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  ext a b
  have point := congrArg (fun M : Matrix (I × I) Unit K => M (b, a) ()) eq'
  change (∑ t : I × I, inv (b, a) t * (if t.1 = t.2 then 1 else 0)) = C a b at point
  simpa [weightOfInverse, Fintype.sum_prod_type, mul_ite] using point

omit [Fintype I] [DecidableEq I] in
theorem partial₂_scale_weight [Fintype J] (r : K) (C : Matrix J J K)
    (M : Matrix (I × J) (I × J) A) :
    partial₂ (r • C) M = r • partial₂ C M := by
  ext a b
  simp [partial₂, Algebra.smul_def, Finset.mul_sum, mul_assoc]

omit [Fintype I] in
theorem mapScalar_firstPair (R : Matrix (I × I) (I × I) K) :
    (mapScalar (firstPair R) : Matrix (I × I × I) (I × I × I) A) =
      firstPair (mapScalar R) := by
  ext ⟨a, b, c⟩ ⟨i, j, k⟩
  by_cases h : c = k <;> simp [firstPair, liftFirst, mapScalar, h]

omit [Fintype I] in
theorem mapScalar_lastPair (R : Matrix (I × I) (I × I) K) :
    (mapScalar (lastPair R) : Matrix (I × I × I) (I × I × I) A) =
      lastPair (mapScalar R) := by
  ext ⟨a, b, c⟩ ⟨i, j, k⟩
  by_cases h : a = i <;> simp [lastPair, mapScalar, h]

/-- Equation (2.14) for the forward conjugation, with the weight constructed
from the inverse partial transpose rather than taken as extra input. -/
theorem forward_conjugation_of_closed
    (R S inv : Matrix (I × I) (I × I) K)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (X : Matrix I I A) :
    partial₂ (weightOfInverse inv) (mapScalar R * liftFirst X * mapScalar S) =
      scalarDiag (weighted (weightOfInverse inv) X) := by
  apply conjugationTrace_eq_traceDiagonal_of_closed _ R S inv hRS hSR hLeft
  · simpa only [mapScalar_mul, mapScalar_firstPair, mapScalar_lastPair] using
      congrArg (mapScalar (A := A)) hBraid
  · exact partial₂_R_eq_one_of_closed R inv hRight

end ClosedConjugation

section ReverseConjugation

variable {F B J : Type*} [CommRing F] [Ring B] [Algebra F B] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem partial₂_sub (C : Matrix J J F) (M N : Matrix (J × J) (J × J) B) :
    partial₂ C (M - N) = partial₂ C M - partial₂ C N := by
  ext a b
  simp [partial₂, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq J] in
theorem partial₂_smul (r : F) (C : Matrix J J F) (M : Matrix (J × J) (J × J) B) :
    partial₂ C (r • M) = r • partial₂ C M := by
  ext a b
  simp [partial₂, Finset.smul_sum]

/-- For a Hecke braiding the two conjugate traces coincide, by the Markov
normalization. The argument uses the difference between `R` and `R⁻¹`. -/
theorem reverse_conjugation_of_hecke (C : Matrix J J F) (X : Matrix J J B)
    (R S : Matrix (J × J) (J × J) B) (δ : F)
    (hS : S = R - δ • 1) (hMarkov : partial₂ C R = 1) :
    partial₂ C (S * liftFirst X * R) = partial₂ C (R * liftFirst X * S) := by
  rw [hS, sub_mul, sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    mul_sub, Matrix.mul_smul, Matrix.mul_one, partial₂_sub, partial₂_sub,
    partial₂_smul, partial₂_smul, partial₂_liftFirst_mul, partial₂_mul_liftFirst,
    hMarkov, Matrix.mul_one, Matrix.one_mul]

/-- Both identities (2.14) and the reflection relation imply that every
quantum trace of a matrix power commutes with every entry of that matrix. -/
theorem weights_from_closed_commute_of_hecke (L : Matrix J J B)
    (R S inv : Matrix (J × J) (J × J) F) (δ : F)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (hS : S = R - δ • 1)
    (hre : mapScalar R * liftFirst L * mapScalar R * liftFirst L =
      liftFirst L * mapScalar R * liftFirst L * mapScalar R)
    (k : ℕ) (a b : J) :
    weighted (weightOfInverse inv) (L ^ k) * L a b =
      L a b * weighted (weightOfInverse inv) (L ^ k) := by
  have hRS' : mapScalar R * mapScalar S = (1 : Matrix (J × J) (J × J) B) := by
    rw [← mapScalar_mul, hRS, mapScalar_one]
  have hSR' : mapScalar S * mapScalar R = (1 : Matrix (J × J) (J × J) B) := by
    rw [← mapScalar_mul, hSR, mapScalar_one]
  have hS' : mapScalar S = mapScalar R - δ • (1 : Matrix (J × J) (J × J) B) := by
    rw [hS]
    ext a b
    simp only [mapScalar, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.smul_apply,
      Matrix.one_apply, sub_right_inj]
    by_cases h : a = b <;> simp [h, Algebra.smul_def]
  refine weighted_power_commutes (weightOfInverse inv) L _ _ hRS' hSR' hre ?_ ?_ k a b
  · intro X
    exact forward_conjugation_of_closed R S inv hRS hSR hLeft hRight hBraid X
  · intro X
    rw [reverse_conjugation_of_hecke _ X _ _ δ hS' (partial₂_R_eq_one_of_closed _ _ hRight)]
    exact forward_conjugation_of_closed R S inv hRS hSR hLeft hRight hBraid X

end ReverseConjugation

section UniversalCenter

variable {F J : Type*} [CommRing F] [Fintype J] [DecidableEq J]

/-- Commuting with the universal generating entries implies commuting with
every element of the reflection equation algebra. -/
theorem commute_all_of_commute_generators
    (R : Matrix (J × J) (J × J) F) {z : Reflection.Algebra R}
    (h : ∀ a b, z * Reflection.generators R a b = Reflection.generators R a b * z)
    (w : Reflection.Algebra R) : z * w = w * z := by
  obtain ⟨a, rfl⟩ : ∃ a, Reflection.quotientHom R a = w :=
    (Reflection.congruence R).mkₐ_surjective w
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact (Algebra.commutes r z).symm
  | grade1 x => exact h x.1 x.2
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- The quantum power sums of a closed Hecke braiding are central in its
universal reflection equation algebra. -/
theorem weighted_power_central_of_closed
    (R S inv : Matrix (J × J) (J × J) F) (δ : F)
    (hRS : R * S = 1) (hSR : S * R = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (hS : S = R - δ • 1) (k : ℕ) :
    weighted (weightOfInverse inv) (Reflection.generators R ^ k) ∈
      Subalgebra.center F (Reflection.Algebra R) := by
  refine Subalgebra.mem_center_iff.mpr fun w => (commute_all_of_commute_generators R ?_ w).symm
  exact weights_from_closed_commute_of_hecke (Reflection.generators R)
    R S inv δ hRS hSR hLeft hRight hBraid hS (Reflection.generators_satisfy R) k

/-- The quadratic Hecke relation supplies the inverse needed for quantum
power-sum centrality. -/
theorem weighted_power_central_of_hecke
    (R inv : Matrix (J × J) (J × J) F) (δ : F)
    (hquad : R * R = 1 + δ • R)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1)
    (hBraid : firstPair R * lastPair R * firstPair R = lastPair R * firstPair R * lastPair R)
    (k : ℕ) :
    weighted (weightOfInverse inv) (Reflection.generators R ^ k) ∈
      Subalgebra.center F (Reflection.Algebra R) := by
  refine weighted_power_central_of_closed R (R - δ • 1) inv δ ?_ ?_ hLeft hRight hBraid rfl k
  · rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, hquad, add_sub_cancel_right]
  · rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, hquad, add_sub_cancel_right]

end UniversalCenter

end QuantumCharacteristicIdentities.Trace

