module

public import QuantumCharacteristicIdentities.Antisymmetrizer
public import QuantumCharacteristicIdentities.NewtonContraction
public import QuantumCharacteristicIdentities.Symmetrizer
public import QuantumCharacteristicIdentities.TopTrace

/-! # The quantum Newton identity for matrix generators

The top projector is written as a normalized column times a row. Its
eigenrelations provide the two top caps, and commutation with the
symmetrizer gives the multiplicative trace compression.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open BraidWord
open scoped BigOperators

variable {K A D : Type*} [Ring A] [Fintype D] [DecidableEq D]

section CoefficientRing

variable [CommRing K] [Algebra K A]

/-- Contract a matrix with a scalar row on the left and scalar column on the right. -/
def matrixContraction (u v : D → K) : Matrix D D A →ₗ[K] A where
  toFun X := (Trace.scalarRow v * X * Trace.scalarColumn u : Matrix Unit Unit A) () ()
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' a X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply]

end CoefficientRing

variable [Field K] [Algebra K A]

omit [DecidableEq D] in
/-- Scaling the covector scales the contraction. -/
theorem matrixContraction_scale_covector (c : K) (u v : D → K) (X : Matrix D D A) :
    matrixContraction u (fun a => c * v a) X = c • matrixContraction u v X := by
  have hrow : (Trace.scalarRow (fun a => c * v a) : Matrix Unit D A) = c • Trace.scalarRow v := by
    ext a b
    simp only [Trace.scalarRow, Matrix.smul_apply, Algebra.smul_def, map_mul]
  change (Trace.scalarRow (fun a => c * v a) * X * Trace.scalarColumn u : Matrix Unit Unit A) () () = _
  rw [hrow, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply]
  rfl

/-- The normalized minor of degree `j` in the matrix realization. -/
def matrixMinor (q : K) (p : ℕ) (r : ℕ → Matrix D D A) (u v : D → K) (j : ℕ) : A :=
  if j = 0 then 1 else minorNormalization q p j • matrixContraction u v (ascending r 0 j ^ j)

@[simp] theorem matrixMinor_zero (q : K) (p : ℕ) (r : ℕ → Matrix D D A) (u v : D → K) :
    matrixMinor q p r u v 0 = 1 := rfl

/-- The unnormalized Levi-Civita covector is compensated by the factor
`1 / ‖ε_q‖²` in the 1995 minor normalization (2.12). -/
theorem matrixMinor_unnormalized (q : K) (p : ℕ) (r : ℕ → Matrix D D A) (u : D → K)
    (d : K) {j : ℕ} (hj : 0 < j) :
    matrixMinor q p r u (fun a => d⁻¹ * u a) j =
      (minorNormalization q p j / d) • matrixContraction u u (ascending r 0 j ^ j) := by
  simp only [matrixMinor, hj.ne', ↓reduceIte, matrixContraction_scale_covector,
    smul_smul, div_eq_mul_inv]

theorem matrixContraction_topCaps {q : K} {p : ℕ} (r : ℕ → Matrix D D A) (u v : D → K)
    (hvu : ∑ i, v i * u i = 1)
    (hleft : ∀ k, 0 < k → k < p →
      (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D A) * r k =
        (-q⁻¹ : K) • (Trace.scalarColumn u * Trace.scalarRow v))
    (hright : ∀ k, 0 < k → k < p →
      r k * (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D A) =
        (-q⁻¹ : K) • (Trace.scalarColumn u * Trace.scalarRow v)) :
    TopContraction q r p (matrixContraction u v : Matrix D D A →ₗ[K] A) := by
  let U : Matrix D Unit A := Trace.scalarColumn u
  let V : Matrix Unit D A := Trace.scalarRow v
  let P : Matrix D D A := U * V
  have hVU : V * U = 1 := Trace.scalar_row_column_eq_one u v hvu
  have hVP : V * P = V := by simp only [P, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have hPU : P * U = U := by simp only [P, Matrix.mul_assoc, hVU, Matrix.mul_one]
  have row (k : ℕ) (hk : 0 < k) (hkp : k < p) : V * r k = (-q⁻¹ : K) • V := by
    calc
      V * r k = (V * P) * r k := by rw [hVP]
      _ = V * (P * r k) := by rw [Matrix.mul_assoc]
      _ = V * ((-q⁻¹ : K) • P) := by rw [show P * r k = (-q⁻¹ : K) • P from hleft k hk hkp]
      _ = _ := by rw [Matrix.mul_smul, hVP]
  have col (k : ℕ) (hk : 0 < k) (hkp : k < p) : r k * U = (-q⁻¹ : K) • U := by
    calc
      r k * U = r k * (P * U) := by rw [hPU]
      _ = (r k * P) * U := (Matrix.mul_assoc (r k) P U).symm
      _ = ((-q⁻¹ : K) • P) * U := by rw [show r k * P = (-q⁻¹ : K) • P from hright k hk hkp]
      _ = _ := by rw [Matrix.smul_mul, hPU]
  constructor
  · change (V * (1 : Matrix D D A) * U) () () = 1
    rw [Matrix.mul_one, hVU, Matrix.one_apply_eq]
  · intro k hk hkp X
    change (V * (r k * X) * U) () () = (-q⁻¹ : K) • (V * X * U) () ()
    rw [← Matrix.mul_assoc V, row k hk hkp, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply]
  · intro k hk hkp X
    change (V * (X * r k) * U) () () = (-q⁻¹ : K) • (V * X * U) () ()
    rw [Matrix.mul_assoc V (X * r k) U, Matrix.mul_assoc X (r k) U, col k hk hkp,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, ← Matrix.mul_assoc]

omit [DecidableEq D] in
/-- A row-column contraction is multiplicative with a left factor commuting
with the rank-one projector. -/
theorem matrixContraction_mul_of_commute_projector (u v : D → K)
    (hvu : ∑ i, v i * u i = 1) (S Y : Matrix D D A)
    (hS : Commute S (Trace.scalarColumn u * Trace.scalarRow v)) :
    matrixContraction u v (S * Y) = matrixContraction u v S * matrixContraction u v Y := by
  let U : Matrix D Unit A := Trace.scalarColumn u
  let V : Matrix Unit D A := Trace.scalarRow v
  let P : Matrix D D A := U * V
  let C : Matrix Unit Unit A := V * S * U
  have hVU : V * U = 1 := Trace.scalar_row_column_eq_one u v hvu
  have hVP : V * P = V := by simp only [P, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have hrow : V * S = C * V := by
    calc
      V * S = (V * P) * S := by rw [hVP]
      _ = V * (P * S) := by rw [Matrix.mul_assoc]
      _ = V * (S * P) := by rw [show P * S = S * P from hS.eq.symm]
      _ = C * V := by simp only [C, P, Matrix.mul_assoc]
  change (V * (S * Y) * U) () () = C () () * (V * Y * U) () ()
  calc
    _ = ((V * S) * Y * U) () () := by rw [Matrix.mul_assoc V S Y]
    _ = ((C * V) * Y * U) () () := by rw [hrow]
    _ = (C * (V * Y * U)) () () := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]

private theorem braidSymmetrizer_eq_symmetrize (r : ℕ → Matrix D D A) (p : ℕ) (X : Matrix D D A) :
    braidSymmetrizer r p X = Hecke.symmetrize (fun j => r (j + 1)) X p := by
  unfold braidSymmetrizer Hecke.symmetrize
  apply Finset.sum_congr rfl
  intro k hk
  clear hk
  induction k with
  | zero => simp [ascending, descending, Hecke.transported]
  | succ k ih =>
    rw [Hecke.transported, ← ih, descending_split r 1 k 1, ascending_split r 1 k 1]
    simp only [ascending, descending, one_mul, mul_one, Matrix.mul_assoc]
    rw [Nat.add_comm 1 k]

/-- The normalized top projector gives the power-sum trace and contracted
minor formulation of the quantum Newton identity. Index `0` of `r` is the
matrix of generators on the first tensor leg, and `r k` for `1 ≤ k < p` is
the braid operator on slots `k,k+1`. -/
private theorem matrixQuantumNewton_unbounded {q : K} {p : ℕ} (hq : q ≠ 0)
    (r : ℕ → Matrix D D A) (u v : D → K)
    (hvu : ∑ a, v a * u a = 1)
    (hquad : ∀ k, 0 < k → k < p → r k * r k = 1 + (q - q⁻¹) • r k)
    (braid : ∀ k, 0 < k → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → Commute (r k) (r l))
    (reflection : r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • r (k + 1)) (q ^ 2) p)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hip : i ≤ p) :
    QuantumNewton q (fun k => newtonWeight q p • matrixContraction u v (r 0 ^ k))
      (matrixMinor q p r u v) i := by
  let P : Matrix D D A := Trace.scalarColumn u * Trace.scalarRow v
  let system : Hecke.System K (Matrix D D A) (q ^ 2) (p - 1) :=
    Hecke.System.ofBraid q hq (fun k => r (k + 1))
      (fun k hk => hquad (k + 1) (by omega) (by omega))
      (fun k _ => braid (k + 1) (by omega))
      (fun k l hkl _ => far (k + 1) (l + 1) (by omega))
  have hgeom (k : ℕ) (hk : k < p) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [show Hecke.geometric (q ^ 2) (k + 1) = qInteger q (k + 1) * q ^ k
      from (qInteger_succ_mul_pow q hq k).symm, qInteger]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega)))
      (pow_ne_zero _ hq)
  have hP' : P = Hecke.antisymmetrizer system.T (q ^ 2) p := hP
  have hcancel : (-q⁻¹ : K) * (-q) = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ hq]
  have leftP (k : ℕ) (hk : 0 < k) (hkp : k < p) : P * r k = (-q⁻¹ : K) • P := by
    have hT : P * ((-q : K) • r k) = P := by
      rw [hP']
      simpa only [system, Hecke.System.ofBraid, Nat.sub_add_cancel hk] using
        system.right_eigen (n := p) (i := k - 1) (by omega) hgeom (by omega)
    calc
      _ = (-q⁻¹ : K) • ((-q : K) • (P * r k)) := by rw [smul_smul, hcancel, one_smul]
      _ = _ := by rw [← mul_smul_comm, hT]
  have rightP (k : ℕ) (hk : 0 < k) (hkp : k < p) : r k * P = (-q⁻¹ : K) • P := by
    have hT : ((-q : K) • r k) * P = P := by
      rw [hP']
      simpa only [system, Hecke.System.ofBraid, Nat.sub_add_cancel hk] using
        system.left_eigen (n := p) (i := k - 1) (by omega) (by omega)
    calc
      _ = (-q⁻¹ : K) • ((-q : K) • (r k * P)) := by rw [smul_smul, hcancel, one_smul]
      _ = _ := by rw [← smul_mul_assoc, hT]
  let C : Matrix D D A →ₗ[K] A := matrixContraction u v
  have hc : TopContraction q r p C := matrixContraction_topCaps r u v hvu leftP rightP
  apply hc.quantumNewton braid far reflection _ _ hweight hi hip
  intro k Y
  have hcomm : Commute (braidSymmetrizer r p (r 0 ^ k)) P := by
    rw [show P = Hecke.antisymmetrizer (fun j => (-q : K) • r (j + 1)) (q ^ 2) p from hP,
      braidSymmetrizer_eq_symmetrize]
    apply Hecke.commute_antisymmetrizer
    intro j hj
    apply Commute.smul_right
    exact Hecke.symmetrize_commutes (fun j => r (j + 1)) (r 0 ^ k) (q - q⁻¹) p j hj
      (hquad (j + 1) (by omega) hj) (fun i _ => braid (i + 1) (by omega))
      (fun a b _ hab => far (a + 1) (b + 1) (by omega))
      (fun a _ ha => (far 0 (a + 1) (by omega)).pow_left k)
  change C (braidSymmetrizer r p (r 0 ^ k) * Y) = _
  rw [show C (braidSymmetrizer r p (r 0 ^ k) * Y) = C (braidSymmetrizer r p (r 0 ^ k)) * C Y
    from matrixContraction_mul_of_commute_projector u v hvu _ _ hcomm, hc.symmetrizer_eval]

/-- The matrix quantum Newton relation uses only braid operators on the `p`
tensor legs. Values of `r` outside these legs do not occur in the theorem. -/
theorem matrixQuantumNewton {q : K} {p : ℕ} (hq : q ≠ 0) (r : ℕ → Matrix D D A) (u v : D → K)
    (hvu : ∑ a, v a * u a = 1)
    (hquad : ∀ k, 0 < k → k < p → r k * r k = 1 + (q - q⁻¹) • r k)
    (braid : ∀ k, 0 < k → k + 1 < p → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l < p → Commute (r k) (r l))
    (reflection : 1 < p → r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • r (k + 1)) (q ^ 2) p)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hip : i ≤ p) :
    QuantumNewton q (fun k => newtonWeight q p • matrixContraction u v (r 0 ^ k))
      (matrixMinor q p r u v) i := by
  let t (k : ℕ) := if k < p then r k else 0
  have agree {k : ℕ} (hk : k < p) : t k = r k := ite_eq_left hk
  have vanish {k : ℕ} (hk : ¬k < p) : t k = 0 := ite_eq_right hk
  have hzero : t 0 = r 0 := agree (hi.trans_le hip)
  have hP' : (Trace.scalarColumn u * Trace.scalarRow v : Matrix D D A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • t (k + 1)) (q ^ 2) p := by
    rw [hP]
    apply Hecke.antisymmetrizer_congr
    intro k hk
    rw [agree hk]
  have hbraid' (k : ℕ) (hk : 0 < k) :
      t k * t (k + 1) * t k = t (k + 1) * t k * t (k + 1) := by
    by_cases hk' : k + 1 < p
    · rw [agree hk', agree (show k < p by omega), braid k hk hk']
    · simp only [vanish hk', mul_zero, zero_mul]
  have hfar' (k l : ℕ) (hkl : k + 1 < l) : Commute (t k) (t l) := by
    by_cases hl : l < p
    · simpa only [agree hl, agree (show k < p by omega)] using far k l hkl hl
    · rw [vanish hl]
      exact Commute.zero_right _
  have href' : t 1 * t 0 * t 1 * t 0 = t 0 * t 1 * t 0 * t 1 := by
    by_cases h : 1 < p
    · rw [agree h, hzero, reflection h]
    · simp [vanish h]
  have ha (a n : ℕ) (han : a + n ≤ p) : ascending t a n = ascending r a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => rw [ascending, ascending, agree (show a < p by omega), ih _ (by omega)]
  have hm (j : ℕ) (hj : j ≤ p) : matrixMinor q p t u v j = matrixMinor q p r u v j := by
    simp only [matrixMinor, ha 0 j (by omega)]
  have hNewton := matrixQuantumNewton_unbounded hq t u v hvu
    (fun k hk hl => by simpa only [agree hl] using hquad k hk hl) hbraid' hfar' href' hP' hweight hi hip
  unfold QuantumNewton at hNewton ⊢
  rw [hzero, hm i hip] at hNewton
  convert hNewton using 2
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm j ((Finset.mem_range.mp hj).le.trans hip)]

section Weighted

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The tensor contraction defining the power sums is the quantum trace
with the top weight, scaled by `newtonWeight q p`. -/
theorem matrixContraction_liftFirst_pow (u v : I × J → K) (L : Matrix I I A) (k : ℕ) :
    matrixContraction u v ((Trace.liftFirst L : Matrix (I × J) (I × J) A) ^ k) =
      Trace.weighted (Trace.topWeight u v) (L ^ k) := by
  rw [← Trace.liftFirst_pow]
  exact Trace.scalar_row_liftFirst_column u v _

/-- Vanishing of the next antisymmetrizer gives the first-leg compression
used in the closed trace normalization. -/
theorem firstCompression_of_vanishing {q : K} (hq : q ≠ 0) (k : ℕ)
    (s : Hecke.System K (Matrix (Trace.TripleIndex I J) (Trace.TripleIndex I J) K) (q ^ 2) (k + 1))
    (R : Matrix (I × I) (I × I) K) (u v : I × J → K)
    (hfirst : s.originalGenerator q 0 = Trace.firstTwo R)
    (hP : Hecke.antisymmetrizer (s.shift 1).T (q ^ 2) (k + 1) =
      Trace.insertTop u * Trace.removeTop v)
    (hnext : Hecke.antisymmetrizer s.T (q ^ 2) (k + 2) = 0)
    (hweight : ∀ n, 0 < n → n ≤ k + 2 → newtonWeight q n ≠ 0) :
    let P := Trace.insertTop u * Trace.removeTop v
    P * Trace.firstTwo R * P = (q / newtonWeight q (k + 1)) • P := by
  have hn (j : ℕ) (hj : j < k + 2) : Hecke.geometric (q ^ 2) (j + 1) ≠ 0 := by
    rw [show Hecke.geometric (q ^ 2) (j + 1) = qInteger q (j + 1) * q ^ j
      from (qInteger_succ_mul_pow q hq j).symm, qInteger]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega)))
      (pow_ne_zero _ hq)
  have hqi : qInteger q (k + 1) ≠ 0 := by
    unfold qInteger
    exact mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega))
  have hcoef : q ^ (k + 1) / qInteger q (k + 1) = q / newtonWeight q (k + 1) := by
    rw [qInteger, Nat.add_sub_cancel, pow_succ]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hq)
  have h := s.paper_compression_first q hq hqi hn
  dsimp only at h ⊢
  simpa only [hfirst, hP, hnext, smul_zero, zero_add, hcoef] using h

/-- Newton's relation with the exact closed-symmetry power sums
`s(k) = q Tr_q(L^k)` and the minors (3.2). The first-leg compression is
the relation (2.19) with the next antisymmetrizer zero. -/
theorem matrixQuantumNewton_closed {q : K} {p : ℕ} (hq : q ≠ 0)
    (R inv : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (r : ℕ → Matrix (I × J) (I × J) A) (u v : I × J → K)
    (hInv : inv * Trace.firstTransposeUnbraided R = 1)
    (hL : r 0 = Trace.liftFirst L)
    (hvu : ∑ a, v a * u a = 1)
    (hquad : ∀ k, 0 < k → k < p → r k * r k = 1 + (q - q⁻¹) • r k)
    (braid : ∀ k, 0 < k → k + 1 < p → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l < p → Commute (r k) (r l))
    (reflection : 1 < p → r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • r (k + 1)) (q ^ 2) p)
    (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    (hcompress : let P := Trace.insertTop u * Trace.removeTop v
      P * Trace.firstTwo R * P = (q / newtonWeight q p) • P)
    {i : ℕ} (hi : 0 < i) (hip : i ≤ p) :
    QuantumNewton q (fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k))
      (matrixMinor q p r u v) i := by
  have hp : 0 < p := hi.trans_le hip
  have hw := hweight p hp le_rfl
  have hC := Trace.weightOfInverse_eq_inv_smul_topWeight R inv hInv u v _ (div_ne_zero hq hw) hvu
    hcompress
  have hs : (fun k => newtonWeight q p • matrixContraction u v (r 0 ^ k)) =
      (fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k)) := by
    funext k
    rw [hL, matrixContraction_liftFirst_pow, hC, Trace.weighted_scale]
    rw [← Algebra.smul_def, smul_smul, inv_div, div_eq_mul_inv, mul_comm q,
      mul_assoc, inv_mul_cancel₀ hq, mul_one]
  rw [← hs]
  exact matrixQuantumNewton hq r u v hvu hquad braid far reflection hP hweight hi hip

/-- Newton's relation for the closed trace when the tensor realization has
a factorized rank-one top projector and vanishing next antisymmetrizer. -/
theorem matrixQuantumNewton_closed_of_vanishing {q : K} (hq : q ≠ 0) (p : ℕ)
    (R inv : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (r : ℕ → Matrix (I × J) (I × J) A) (u v : I × J → K)
    (s : Hecke.System K (Matrix (Trace.TripleIndex I J) (Trace.TripleIndex I J) K) (q ^ 2) (p + 1))
    (hInv : inv * Trace.firstTransposeUnbraided R = 1)
    (hL : r 0 = Trace.liftFirst L)
    (hvu : ∑ a, v a * u a = 1)
    (hquad : ∀ k, 0 < k → k < p + 1 → r k * r k = 1 + (q - q⁻¹) • r k)
    (braid : ∀ k, 0 < k → k + 1 < p + 1 → r k * r (k + 1) * r k = r (k + 1) * r k * r (k + 1))
    (far : ∀ k l, k + 1 < l → l < p + 1 → Commute (r k) (r l))
    (reflection : 1 < p + 1 → r 1 * r 0 * r 1 * r 0 = r 0 * r 1 * r 0 * r 1)
    (hP : (Trace.scalarColumn u * Trace.scalarRow v : Matrix (I × J) (I × J) A) =
      Hecke.antisymmetrizer (fun k => (-q : K) • r (k + 1)) (q ^ 2) (p + 1))
    (hfirst : s.originalGenerator q 0 = Trace.firstTwo R)
    (hshift : Hecke.antisymmetrizer (s.shift 1).T (q ^ 2) (p + 1) =
      Trace.insertTop u * Trace.removeTop v)
    (hnext : Hecke.antisymmetrizer s.T (q ^ 2) (p + 2) = 0)
    (hweight : ∀ k, 0 < k → k ≤ p + 2 → newtonWeight q k ≠ 0)
    {i : ℕ} (hi : 0 < i) (hip : i ≤ p + 1) :
    QuantumNewton q (fun k => q • Trace.weighted (Trace.weightOfInverse inv) (L ^ k))
      (matrixMinor q (p + 1) r u v) i :=
  matrixQuantumNewton_closed hq R inv L r u v hInv hL hvu hquad braid far reflection hP
    (fun k hk hkp => hweight k hk (by omega))
    (firstCompression_of_vanishing hq p s R u v hfirst hshift hnext hweight) hi hip

end Weighted

end QuantumCharacteristicIdentities
