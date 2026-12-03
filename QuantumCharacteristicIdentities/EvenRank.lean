module

public import QuantumCharacteristicIdentities.Antisymmetrizer
public import QuantumCharacteristicIdentities.RightTrace
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Boundary reductions of a top antisymmetrizer

A scalar boundary compression and closedness determine the one-leg
reductions of every pair of right and left vectors in the top projector.
The formula does not require a rank-one decomposition.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Hecke

open Matrix
open scoped BigOperators

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Place the braid on the two rightmost factors, with a spectator on the left. -/
def lastLegBraid (R : Matrix (I × I) (I × I) K) :
    Matrix ((J × I) × I) ((J × I) × I) K :=
  fun a b => if a.1.1 = b.1.1 then R (a.1.2, a.2) (b.1.2, b.2) else 0

private def boundarySlice (R : Matrix (I × I) (I × I) K) (a b : I) :
    Matrix (J × I) (J × I) K :=
  fun x y => lastLegBraid R (x, a) (y, b)

private theorem sandwich_boundarySlice (P : Matrix (J × I) (J × I) K)
    (R : Matrix (I × I) (I × I) K) (a b : I) (x y : J × I) :
    (Trace.liftFirst P * lastLegBraid R * Trace.liftFirst P :
      Matrix ((J × I) × I) ((J × I) × I) K) (x, a) (y, b) =
      (P * boundarySlice R a b * P : Matrix (J × I) (J × I) K) x y := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Trace.liftFirst, boundarySlice]
  simp only [mul_ite, mul_zero]
  congr 1
  funext z
  congr 1
  simp [ite_mul]

omit [DecidableEq I] in
private theorem boundarySlice_contraction (R : Matrix (I × I) (I × I) K)
    (u v : J × I → K) (a b : I) :
    v ⬝ᵥ (boundarySlice R a b *ᵥ u) =
      ((fun ij : I × I => Trace.rightTopWeight u v ij.1 ij.2) ᵥ*
        Trace.firstTransposeUnbraided R) (a, b) := by
  rw [dot_mulVec_eq_sum_sum]
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
    boundarySlice, lastLegBraid, Trace.firstTransposeUnbraided, Trace.rightTopWeight,
    Trace.topWeight, Function.comp_apply, Prod.swap, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_mul]
  have hcollapse (x : J) (j : I) :
      (∑ y : J, ∑ i : I,
        if y = x then v (y, i) * R (i, a) (j, b) * u (x, j) else 0) =
      ∑ i : I, v (x, i) * R (i, a) (j, b) * u (x, j) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  simp only [hcollapse]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ac_rfl

/-- The reduction on the last tensor factor of an arbitrary pair of
projector vectors is their pairing times the right closedness weight.
Taking a dual basis of the top image gives the diagonal reduction in
the proof of Proposition 2.12 of Gurevich (1990). -/
theorem rightTopWeight_of_boundary_compression
    (P : Matrix (J × I) (J × I) K) (R inv : Matrix (I × I) (I × I) K)
    (c : K) (hInv : Trace.firstTransposeUnbraided R * inv = 1)
    (hcompress : Trace.liftFirst P * lastLegBraid R * Trace.liftFirst P =
      c • Trace.liftFirst P)
    (u v : J × I → K) (hu : P *ᵥ u = u) (hv : v ᵥ* P = v) :
    Trace.rightTopWeight u v = (c * (v ⬝ᵥ u)) • Trace.rightWeightOfInverse inv := by
  have hslice (a b : I) :
      P * boundarySlice R a b * P = (if a = b then c else 0) • P := by
    ext x y
    have h := congrArg (fun M : Matrix ((J × I) × I) ((J × I) × I) K =>
      M (x, a) (y, b)) hcompress
    rw [sandwich_boundarySlice] at h
    simpa [Trace.liftFirst, smul_eq_mul, mul_ite, ite_mul] using h
  let f (ij : I × I) := Trace.rightTopWeight u v ij.1 ij.2
  let d (ab : I × I) := if ab.1 = ab.2 then (1 : K) else 0
  have hf : f ᵥ* Trace.firstTransposeUnbraided R = (c * (v ⬝ᵥ u)) • d := by
    funext ⟨a, b⟩
    change (f ᵥ* Trace.firstTransposeUnbraided R) (a, b) = _
    change ((fun ij : I × I => Trace.rightTopWeight u v ij.1 ij.2) ᵥ*
      Trace.firstTransposeUnbraided R) (a, b) = _
    rw [← boundarySlice_contraction R u v a b]
    have h : v ⬝ᵥ ((P * boundarySlice R a b * P) *ᵥ u) =
        v ⬝ᵥ (boundarySlice R a b *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, dotProduct_mulVec, hv,
        dotProduct_mulVec]
    rw [← h, hslice, Matrix.smul_mulVec, hu, dotProduct_smul]
    by_cases hab : a = b <;> simp [d, hab, smul_eq_mul]
  have hsolved : f = (c * (v ⬝ᵥ u)) • (d ᵥ* inv) := by
    rw [← Matrix.vecMul_one f, ← hInv, ← Matrix.vecMul_vecMul, hf, Matrix.smul_vecMul]
  ext i j
  have h := congrFun hsolved (i, j)
  change Trace.rightTopWeight u v i j = _ at h
  simpa [d, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Trace.rightWeightOfInverse,
    ite_mul] using h

/-- The preceding contraction applies to the Hecke top when the next
antisymmetrizer vanishes and the last-generator and top placements agree. -/
theorem rightTopWeight_of_vanishing_next {q : K} (hq : q ≠ 0) (n : ℕ)
    (s : System K (Matrix ((J × I) × I) ((J × I) × I) K) (q ^ 2) (n + 1))
    (P : Matrix (J × I) (J × I) K) (R inv : Matrix (I × I) (I × I) K)
    (hInv : Trace.firstTransposeUnbraided R * inv = 1)
    (hP : antisymmetrizer s.T (q ^ 2) (n + 1) = Trace.liftFirst P)
    (hR : s.originalGenerator q n = lastLegBraid R)
    (hInt : qInteger q (n + 1) ≠ 0)
    (hNum : ∀ k < n + 2, geometric (q ^ 2) (k + 1) ≠ 0)
    (hnext : antisymmetrizer s.T (q ^ 2) (n + 2) = 0)
    (u v : J × I → K) (hu : P *ᵥ u = u) (hv : v ᵥ* P = v) :
    Trace.rightTopWeight u v =
      ((q ^ (n + 1) / qInteger q (n + 1)) * (v ⬝ᵥ u)) • Trace.rightWeightOfInverse inv := by
  apply rightTopWeight_of_boundary_compression P R inv _ hInv _ u v hu hv
  have h := s.paper_compression q hq (k := n) (le_refl _) hInt hNum
  dsimp only at h
  simpa only [hP, hR, hnext, smul_zero, zero_add] using h

/-- An idempotent whose two complementary reductions are scalar on
its image has one-dimensional image, provided that image is nonzero. -/
theorem rank_one_of_complementary_reductions (P : Matrix (I × J) (I × J) K)
    (hP : P * P = P) (hne : P ≠ 0) (C : Matrix I I K) (B : Matrix J J K)
    (hLeft : ∀ u v : I × J → K, P *ᵥ u = u → v ᵥ* P = v →
      Trace.topWeight u v = (v ⬝ᵥ u) • C)
    (hRight : ∀ u v : I × J → K, P *ᵥ u = u → v ᵥ* P = v →
      Trace.rightTopWeight u v = (v ⬝ᵥ u) • B) :
    Module.finrank K (LinearMap.range P.mulVecLin) = 1 := by
  let D := LinearMap.range P.mulVecLin
  let m := Module.finrank K D
  have hm : 0 < m := by
    by_contra! h
    apply hne
    have hbot : D = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hz : P.mulVecLin = 0 := LinearMap.range_eq_bot.mp hbot
    apply Matrix.toLin'.injective
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_zero] using hz
  by_contra! h
  change m ≠ 1 at h
  let i : Fin m := ⟨0, hm⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro hh
    have := congrArg Fin.val hh
    simp [i, j] at this
  let e := Module.finBasis K D
  let u (a : Fin m) : I × J → K := (e a).1
  let l (a : Fin m) : ((I × J) → K) →ₗ[K] K :=
    (e.coord a).comp P.mulVecLin.rangeRestrict
  let v (a : Fin m) (b : I × J) := l a (Pi.single (M := fun _ => K) b 1)
  have hpform (a : Fin m) : P.mulVecLin.rangeRestrict (u a) = e a := by
    apply Subtype.ext
    obtain ⟨y, hy⟩ := (e a).2
    change P *ᵥ u a = u a
    rw [← show P *ᵥ y = u a from hy, Matrix.mulVec_mulVec, hP]
  have hu (a : Fin m) : P *ᵥ u a = u a := congrArg Subtype.val (hpform a)
  have hvalue (a : Fin m) (x : I × J → K) : v a ⬝ᵥ x = l a x := by
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, v, mul_comm]
  have hv (a : Fin m) : v a ᵥ* P = v a := by
    funext b
    let y := Pi.single (M := fun _ : I × J => K) b 1
    have h' : P.mulVecLin.rangeRestrict (P *ᵥ y) = P.mulVecLin.rangeRestrict y := by
      apply Subtype.ext
      change P *ᵥ (P *ᵥ y) = P *ᵥ y
      rw [Matrix.mulVec_mulVec, hP]
    calc
      (v a ᵥ* P) b = (v a ᵥ* P) ⬝ᵥ y := by
        simp [dotProduct, y, Pi.single_apply, mul_ite]
      _ = v a ⬝ᵥ (P *ᵥ y) := (dotProduct_mulVec _ _ _).symm
      _ = l a (P *ᵥ y) := hvalue _ _
      _ = v a b := congrArg (e.coord a) h'
  have hpairs (a b : Fin m) : v a ⬝ᵥ u b = if a = b then 1 else 0 := by
    rw [hvalue, show l a (u b) = e.coord a (e b) from congrArg (e.coord a) (hpform b)]
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  let U (a : Fin m) : Matrix I J K := fun b c => u a (b, c)
  let V (a : Fin m) : Matrix J I K := fun b c => v a (c, b)
  have hU (a b : Fin m) : U b * V a = if a = b then C else 0 := by
    change Trace.topWeight (u b) (v a) = _
    rw [hLeft (u b) (v a) (hu b) (hv a), hpairs]
    split <;> simp
  have hV (a b : Fin m) : V a * U b = if a = b then Bᵀ else 0 := by
    have hv' := congrArg Matrix.transpose (hRight (u b) (v a) (hu b) (hv a))
    have he : V a * U b = (Trace.rightTopWeight (u b) (v a))ᵀ := by
      ext x y
      rw [Matrix.mul_apply]
      simp [U, V, Trace.rightTopWeight, Trace.topWeight, mul_comm]
    rw [he, hv', Matrix.transpose_smul, hpairs]
    split <;> simp
  have htrace : Matrix.trace C = 1 := by
    have hc := hLeft (u i) (v i) (hu i) (hv i)
    rw [hpairs, ite_eq_left rfl, one_smul] at hc
    rw [← hc]
    exact Trace.trace_topWeight _ _ (by simpa [dotProduct] using hpairs i i)
  have hsquare : C * C = 0 := by
    calc
      C * C = (U i * V i) * (U j * V j) := by
        congr 1
        · simpa using (hU i i).symm
        · simpa using (hU j j).symm
      _ = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V i) (U j), hV i j, ite_eq_right hij,
          Matrix.zero_mul, Matrix.mul_zero]
  have hnil : IsNilpotent C := ⟨2, by simpa [pow_two] using hsquare⟩
  exact one_ne_zero (htrace.symm.trans (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero)

end QuantumCharacteristicIdentities.Hecke

namespace QuantumCharacteristicIdentities.Hecke

open scoped BigOperators

section Fusion

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The antisymmetrizer on the consecutive factors starting at position `a`. -/
def blockProjector (t : ℕ → A) (z : K) (a n : ℕ) : A :=
  antisymmetrizer (fun i => t (a + i)) z n

/-- Move a block of `p` factors across the next `m` factors, one at a time. -/
def fusedWord (t : ℕ → A) (p : ℕ) : ℕ → A
  | 0 => 1
  | m + 1 => word t m p * fusedWord t p m

private theorem word_split (t : ℕ → A) (a m n : ℕ) :
    word t a (m + n) = word t a m * word t (a + m) n := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, word_succ, ih, word_succ, mul_assoc]
    congr 3
    omega

variable {z : K} {size : ℕ} (s : System K A z size)

private theorem block_left {a n i : ℕ} (hb : a + n ≤ size + 1)
    (hi : a ≤ i) (hi' : i + 1 < a + n) :
    s.T i * blockProjector s.T z a n = blockProjector s.T z a n := by
  have h := (s.shift a).left_eigen (n := n) (i := i - a) (by omega) (by omega)
  change s.T (a + (i - a)) * blockProjector s.T z a n = _ at h
  rwa [show a + (i - a) = i by omega] at h

private theorem block_right {a n i : ℕ} (hb : a + n ≤ size + 1)
    (hn : ∀ k < n, geometric z (k + 1) ≠ 0) (hi : a ≤ i) (hi' : i + 1 < a + n) :
    blockProjector s.T z a n * s.T i = blockProjector s.T z a n := by
  have h := (s.shift a).right_eigen (n := n) (i := i - a) (by omega) hn (by omega)
  change blockProjector s.T z a n * s.T (a + (i - a)) = _ at h
  rwa [show a + (i - a) = i by omega] at h

private theorem commute_block {a n i : ℕ} (hb : a + n ≤ size + 1)
    (hi : i + 1 < a) : Commute (s.T i) (blockProjector s.T z a n) := by
  apply commute_antisymmetrizer z
  intro j hj
  exact s.distant i (a + j) (by omega) (by omega)

private theorem move_previous_single {a p : ℕ} (hp : 0 < p) (hb : a + 1 + p ≤ size) :
    s.T a * (word s.T (a + 1) p * word s.T a p) =
      (word s.T (a + 1) p * word s.T a p) * s.T (a + p) := by
  induction p generalizing a with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      simpa [word_succ, mul_assoc] using s.braid a (by omega)
    | succ p =>
      let X := word s.T (a + 1 + 1) (p + 1)
      let Y := word s.T (a + 1) (p + 1)
      have hd : Commute (s.T a) X := s.distant_word (by omega) _ (by omega)
      have he : s.T (a + 1) * (X * Y) = (X * Y) * s.T (a + (p + 1 + 1)) := by
        have h := ih (a := a + 1) (by omega) (by omega)
        rw [show a + (p + 1 + 1) = a + 1 + (p + 1) by omega]
        exact h
      rw [word_succ, word_succ]
      change s.T a * ((s.T (a + 1) * X) * (s.T a * Y)) =
        ((s.T (a + 1) * X) * (s.T a * Y)) * s.T (a + (p + 1 + 1))
      calc
        _ = s.T a * (s.T (a + 1) * ((X * s.T a) * Y)) := by simp only [mul_assoc]
        _ = (s.T a * s.T (a + 1) * s.T a) * (X * Y) := by
          rw [← hd.eq]
          simp only [mul_assoc]
        _ = (s.T (a + 1) * s.T a * s.T (a + 1)) * (X * Y) := by rw [s.braid a (by omega)]
        _ = s.T (a + 1) * (s.T a * (s.T (a + 1) * (X * Y))) := by simp only [mul_assoc]
        _ = s.T (a + 1) * ((s.T a * X) * (Y * s.T (a + (p + 1 + 1)))) := by
          rw [he]
          simp only [mul_assoc]
        _ = _ := by rw [hd.eq]; simp only [mul_assoc]

private theorem fusedWord_commute_right {p m j : ℕ} (hj : m + p ≤ j) (hb : j < size) :
    Commute (s.T j) (fusedWord s.T p m) := by
  induction m with
  | zero => simp [fusedWord]
  | succ m ih =>
    rw [fusedWord]
    exact (commute_word (fun i _ hi => (s.distant i j (by omega) hb).symm)).mul_right (ih (by omega))

private theorem fusedWord_prefix {p m i : ℕ} (hp : 0 < p) (hm : m + p ≤ size + 1)
    (hi : i + 1 < m) :
    s.T i * fusedWord s.T p m = fusedWord s.T p m * s.T (p + i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : i + 1 < m
    · rw [fusedWord, ← mul_assoc, (s.distant_word h p (by omega)).eq, mul_assoc,
        ih (by omega) h, ← mul_assoc]
    · have hmi : m = i + 1 := by omega
      subst m
      rw [fusedWord, fusedWord]
      calc
        _ = (s.T i * (word s.T (i + 1) p * word s.T i p)) * fusedWord s.T p i := by
          simp only [mul_assoc]
        _ = ((word s.T (i + 1) p * word s.T i p) * s.T (i + p)) * fusedWord s.T p i := by
          rw [move_previous_single s hp (by omega)]
        _ = _ := by
          have hcomm := (fusedWord_commute_right s (p := p) (m := i) (j := i + p) le_rfl
            (by omega)).eq
          rw [mul_assoc _ (s.T (i + p)), hcomm, ← mul_assoc _ (fusedWord s.T p i),
            show p + i = i + p by omega]
          simp only [mul_assoc]

private theorem fusedWord_top {p m i : ℕ} (hm : m + p ≤ size + 1)
    (hi : m ≤ i) (hi' : i + 1 < m + p) :
    s.T i * fusedWord s.T p m = fusedWord s.T p m * s.T (i - m) := by
  induction m generalizing i with
  | zero => simp [fusedWord]
  | succ m ih =>
    rw [fusedWord, ← mul_assoc, s.move_inside_word (by omega) (by omega) (by omega),
      mul_assoc, ih (i := i - 1) (by omega) (by omega) (by omega), ← mul_assoc]
    congr 2
    omega

private theorem shuffle_top_zero {p a : ℕ}
    (hn : geometric z (p + 1) ≠ 0)
    (hnext : blockProjector s.T z a (p + 1) = 0) :
    shuffle (fun i => s.T (a + i)) z p * blockProjector s.T z a p = 0 := by
  have h := congrArg (fun q : A => geometric z (p + 1) • q) hnext
  unfold blockProjector at h ⊢
  rwa [antisymmetrizer_step, smul_smul, mul_inv_cancel₀ hn, one_smul, smul_zero] at h

private theorem word_shift (t : ℕ → A) (a b n : ℕ) :
    word (fun k => t (a + k)) b n = word t (a + b) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [word_succ, word_succ, ih, Nat.add_assoc]

/-- A single crossing of a top block is proportional to the overlap of
the two one-position translates of its projector. -/
theorem System.single_top_crossing {p a : ℕ}
    (hb : a + p ≤ size) (_hp : 0 < p)
    (hn : ∀ k < p + 1, geometric z (k + 1) ≠ 0)
    (hnext : blockProjector s.T z a (p + 1) = 0) :
    word s.T a p * blockProjector s.T z a p =
      -(z * geometric z p) •
        (blockProjector s.T z (a + 1) p * blockProjector s.T z a p) := by
  let P := blockProjector s.T z a p
  let Q := blockProjector s.T z (a + 1) p
  have hQ : Q * (word s.T a p * P) = word s.T a p * P := by
    apply antisymmetrizer_mul_of_eigen _ _ (fun j hj => hn j (by omega))
    intro i hi
    have ht := s.move_inside_word (j := a + 1 + i) (a := a) (k := p) (by omega) (by omega) hb
    change s.T (a + 1 + i) * (word s.T a p * P) = _
    rw [← mul_assoc, ht, mul_assoc, block_left s (by omega) (by omega) (by omega)]
  have h := congrArg (Q * ·) (shuffle_top_zero s (hn p (by omega)) hnext)
  change Q * (shuffle (fun i => s.T (a + i)) z p * P) = Q * 0 at h
  rw [mul_zero] at h
  have hQ' : Q * word s.T a p * P = word s.T a p * P := by rw [mul_assoc, hQ]
  rw [← mul_assoc, shuffle, Finset.sum_range_succ', mul_add, add_mul] at h
  simp only [pow_zero, one_smul, word_shift, chain, Nat.add_zero, Nat.sub_zero,
    Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, hQ'] at h
  have htail :
      (∑ b ∈ Finset.range p, z ^ (b + 1) • (Q * word s.T (a + (b + 1)) (p - (b + 1)) * P)) =
        (z * geometric z p) • (Q * P) := by
    rw [geometric, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b hb' => ?_
    rw [mul_word_of_eigen _ (fun i hlo hhi => block_right s (by omega)
      (fun j hj => hn j (by omega)) (by omega) (by omega)), pow_succ']
  rw [htail] at h
  exact eq_neg_of_add_eq_zero_right h |>.trans (neg_smul _ _).symm

private def truncateBlock (a n : ℕ) (h : a + n ≤ size) : System K A z n where
  T i := s.T (a + i)
  quadratic i hi := s.quadratic _ (by omega)
  braid i hi := by simpa only [Nat.add_assoc] using s.braid (a + i) (by omega)
  distant i j hij hj := s.distant _ _ (by omega) (by omega)

private theorem unop_reverse_word (a n b k : ℕ) (hb : b + k ≤ n) :
    MulOpposite.unop (word (fun i => MulOpposite.op (s.T (a + (n - 1 - i)))) b k) =
      word s.T (a + (n - (b + k))) k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [word_succ, MulOpposite.unop_mul, ih (b + 1) (by omega), word_succ_right]
    rw [show b + 1 + k = b + (k + 1) by omega,
      show a + (n - (b + (k + 1))) + k = a + (n - 1 - b) by omega]
    rfl

/-- Evaluate the first-strand shuffle using only the left eigenrelations
of the shorter shifted projector. The surviving words start at its
left boundary. -/
private theorem eval_first_shuffle {p a : ℕ} (hp : 0 < p) (hb : a + p ≤ size + 1)
    (hn : ∀ k < p, geometric z (k + 1) ≠ 0) (X Y : A)
    (hX : ∀ i, a < i → i + 1 < a + p → X * s.T i = X) :
    X * blockProjector s.T z a p * Y =
      (geometric z p)⁻¹ • (∑ b ∈ Finset.range p,
        z ^ b • (X * word s.T a (p - 1 - b) * Y)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  let t := truncateBlock s a n (by omega)
  let r := t.reverse
  have he : blockProjector s.T z a (n + 1) =
      MulOpposite.unop (antisymmetrizer r.op.T z (n + 1)) := by
    exact (t.antisymmetrizer_reverse hn).symm.trans
      (r.antisymmetrizer_eq_unop le_rfl hn)
  have hshort :
      X * MulOpposite.unop (antisymmetrizer r.op.T z n) = X := by
    have h := antisymmetrizer_mul_of_eigen r.op.T z (n := n)
      (x := MulOpposite.op X) (fun k hk => hn k (by omega)) (fun i hi => by
        apply MulOpposite.unop_injective
        change X * s.T (a + (n - 1 - i)) = X
        exact hX _ (by omega) (by omega))
    exact congrArg MulOpposite.unop h
  rw [he, antisymmetrizer_step, MulOpposite.unop_smul, MulOpposite.unop_mul,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc X, hshort, shuffle, Finset.unop_sum,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b hb' => ?_
  rw [MulOpposite.unop_smul, mul_smul_comm, smul_mul_assoc]
  have hbn := Finset.mem_range.mp hb'
  change z ^ b • (X *
    MulOpposite.unop (word (fun i => MulOpposite.op (s.T (a + (n - 1 - i)))) b (n - b)) * Y) = _
  rw [unop_reverse_word s _ _ _ _ (by omega), show n - (b + (n - b)) = 0 by omega,
    Nat.add_zero, Nat.succ_sub_one]

private theorem eliminate_boundary_word {p a : ℕ} (hap : a < p)
    (hgeom : geometric z (a + 1) ≠ 0) (X E : A)
    (hsmall : ∀ i < a, X * s.T i = X)
    (hlarge : ∀ i, a < i → i < p → X * s.T i = X)
    (hzero : shuffle s.T z p * E = 0) :
    ∃ c : K, X * chain s.T a p * E = c • (X * E) := by
  let T := X * chain s.T a p * E
  let g (b : ℕ) := z ^ b • (X * chain s.T b p * E)
  have hsum : ∑ b ∈ Finset.range (p + 1), g b = 0 := by
    have h := congrArg (X * ·) hzero
    rw [mul_zero, ← mul_assoc, shuffle, Finset.mul_sum, Finset.sum_mul] at h
    simpa only [g, mul_smul_comm, smul_mul_assoc] using h
  have h₁ (b : ℕ) (hb : b ≤ a) : X * chain s.T b p * E = T := by
    unfold T chain
    rw [show p - b = (a - b) + (p - a) by omega, word_split, ← mul_assoc,
      mul_word_of_eigen _ (fun i _ hi => hsmall i (by omega)),
      show b + (a - b) = a by omega]
  have h₂ (b : ℕ) (hb : a < b) : X * chain s.T b p * E = X * E := by
    rw [chain, mul_word_of_eigen _ (fun i hlo hhi => hlarge i (by omega) (by omega))]
  let c₀ : K := ∑ b ∈ Finset.range (p - a), z ^ (a + 1 + b)
  have hsplit : geometric z (a + 1) • T + c₀ • (X * E) = 0 := by
    have hsplit := Finset.sum_range_add g (a + 1) (p - a)
    rw [show a + 1 + (p - a) = p + 1 by omega, hsum] at hsplit
    calc
      _ = (∑ b ∈ Finset.range (a + 1), g b) + ∑ b ∈ Finset.range (p - a), g (a + 1 + b) := by
        congr 1
        · rw [geometric, Finset.sum_smul]
          refine Finset.sum_congr rfl fun b hb => ?_
          dsimp only [g]
          rw [h₁ b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))]
        · unfold c₀
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [g]
          rw [h₂ (a + 1 + b) (by omega)]
      _ = 0 := hsplit.symm
  have hval : geometric z (a + 1) • T = -(c₀ • (X * E)) :=
    eq_neg_of_add_eq_zero_left hsplit
  refine ⟨-((geometric z (a + 1))⁻¹ * c₀), ?_⟩
  change T = _
  calc
    T = (geometric z (a + 1))⁻¹ • (geometric z (a + 1) • T) := by
      rw [smul_smul, inv_mul_cancel₀ hgeom, one_smul]
    _ = _ := by rw [hval, smul_neg, smul_smul, neg_smul]

private theorem commute_left_block {a n i : ℕ} (hi : a + n ≤ i) (hb : i < size) :
    Commute (s.T i) (blockProjector s.T z a n) := by
  apply commute_antisymmetrizer z
  intro j hj
  exact (s.distant (a + j) i (by omega) hb).symm

/-- The block crossing acts on two copies of the top antisymmetric block
by one scalar. This uses only the Hecke relations and vanishing of the
next antisymmetrizer in each required placement. -/
theorem System.fused_top_scalar {p : ℕ} (hp : 0 < p) (hb : p + p ≤ size + 1)
    (hn : ∀ k < p + 1, geometric z (k + 1) ≠ 0)
    (hnext : ∀ a < p, blockProjector s.T z a (p + 1) = 0) :
    let E := blockProjector s.T z 0 p * blockProjector s.T z p p
    ∃ c : K, fusedWord s.T p p * E = c • E := by
  let P a := blockProjector s.T z a p
  let E := P 0 * P p
  let B m := blockProjector s.T z 0 m
  let F m := B m * P m
  have hgeom (m : ℕ) (hm : m ≤ p) (k : ℕ) (hk : k < m) : geometric z (k + 1) ≠ 0 :=
    hn k (by omega)
  have hElo (i : ℕ) (hi : i + 1 < p) : s.T i * E = E := by
    rw [show E = P 0 * P p from rfl, ← mul_assoc]
    exact congrArg (· * P p) (block_left s (a := 0) (n := p) (by omega) (by omega) (by omega))
  have hEhi (i : ℕ) (hi : p ≤ i) (hi' : i + 1 < p + p) : s.T i * E = E := by
    change s.T i * (P 0 * P p) = _
    rw [← mul_assoc, (commute_left_block s (a := 0) (n := p) (by omega) (by omega)).eq,
      mul_assoc, block_left s hb hi hi']
  have hFsmall (m i : ℕ) (hm : m ≤ p) (hi : i + 1 < m) : F m * s.T i = F m := by
    change (B m * P m) * s.T i = _
    rw [mul_assoc, (commute_block s (n := p) (a := m) (by omega) (by omega)).eq.symm, ← mul_assoc,
      block_right s (a := 0) (n := m) (by omega) (hgeom m hm) (by omega) (by omega)]
  have hFbig (m i : ℕ) (hm : m ≤ p) (hi : m ≤ i) (hi' : i + 1 < m + p) :
      F m * s.T i = F m := by
    change (B m * P m) * s.T i = _
    rw [mul_assoc, block_right s (by omega) (hgeom p le_rfl) hi hi']
  have hFP (m : ℕ) (hm : m ≤ p) : F m * P m = F m := by
    have hid := (s.shift m).idempotent (n := p) (by omega) (hgeom p le_rfl)
    change P m * P m = P m at hid
    change (B m * P m) * P m = _
    rw [mul_assoc, hid]
  have hFE (m : ℕ) (hm : m ≤ p) : F m * E = P m * E := by
    have hcomm : Commute (B m) (P m) := by
      apply (commute_antisymmetrizer (n := m) z (x := P m) (t := fun j => s.T (0 + j)) ?_).symm
      intro j hj
      exact (commute_block s (n := p) (a := m) (by omega) (by omega)).symm
    have habs : B m * E = E := antisymmetrizer_mul_of_eigen _ _ (hgeom m hm)
      (fun i hi => hElo (0 + i) (by omega))
    change (B m * P m) * E = _
    rw [hcomm.eq, mul_assoc, habs]
  have hleft (m : ℕ) (hm : m ≤ p) :
      F m * (fusedWord s.T p m * E) = fusedWord s.T p m * E := by
    have hP : P m * (fusedWord s.T p m * E) = fusedWord s.T p m * E := by
      apply antisymmetrizer_mul_of_eigen _ _ (hgeom p le_rfl)
      intro i hi
      rw [← mul_assoc, fusedWord_top s (by omega) (by omega) (by omega), mul_assoc,
        show m + i - m = i by omega, hElo i hi]
    have hB : B m * (fusedWord s.T p m * E) = fusedWord s.T p m * E := by
      apply antisymmetrizer_mul_of_eigen _ _ (hgeom m hm)
      intro i hi
      rw [Nat.zero_add, ← mul_assoc, fusedWord_prefix s hp (by omega) hi, mul_assoc,
        hEhi _ (by omega) (by omega)]
    change (B m * P m) * _ = _
    rw [mul_assoc, hP, hB]
  have hshuffle : shuffle s.T z p * E = 0 := by
    have h := shuffle_top_zero s (a := 0) (hn p (by omega)) (hnext 0 hp)
    change shuffle (fun i => s.T (0 + i)) z p * P 0 = 0 at h
    change shuffle s.T z p * (P 0 * P p) = 0
    rw [← mul_assoc]
    simpa only [Nat.zero_add, zero_mul] using congrArg (· * P p) h
  have heval (a : ℕ) (ha : a < p) : ∃ c : K, F (a + 1) * P a * E = c • (F (a + 1) * E) := by
    let X := F (a + 1)
    obtain ⟨c, hc⟩ := eliminate_boundary_word s ha (hn a (by omega)) X E
      (fun i hi => hFsmall _ _ (by omega) (by omega))
      (fun i hi hpi => hFbig _ _ (by omega) (by omega) (by omega)) hshuffle
    let coef (k : ℕ) := if a + k < p then (1 : K) else c
    have hw (k : ℕ) (hk : k ≤ p - 1) :
        X * word s.T a k * E = coef k • (X * E) := by
      by_cases hk' : a + k < p
      · have he := word_mul_of_eigen s.T (a := a) (k := k) (x := E)
          (fun i _ hi => hElo i (by omega))
        rw [mul_assoc X, he, show coef k = 1 from ite_eq_left hk', one_smul]
      · have he := word_mul_of_eigen s.T (a := p) (k := k - (p - a)) (x := E)
          (fun i hlo hhi => hEhi i hlo (by omega))
        calc
          _ = X * (word s.T a (p - a) * (word s.T p (k - (p - a)) * E)) := by
            conv_lhs => rw [show k = (p - a) + (k - (p - a)) by omega, word_split,
              show a + (p - a) = p by omega]
            simp only [mul_assoc]
          _ = _ := by
            rw [he, ← mul_assoc X]
            change X * chain s.T a p * E = _
            rw [hc, show coef k = c from ite_eq_right hk']
    change ∃ c : K, X * P a * E = c • (X * E)
    refine ⟨(geometric z p)⁻¹ * (∑ b ∈ Finset.range p, z ^ b * coef (p - 1 - b)), ?_⟩
    rw [eval_first_shuffle s hp (by omega) (hgeom p le_rfl) X E
      (fun i hi hi' => hFbig _ _ (by omega) (by omega) (by omega)), ← smul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [hw _ (by omega), smul_smul]
  have hind (m : ℕ) (hm : m ≤ p) : ∃ c : K, fusedWord s.T p m * E = c • (P m * E) := by
    induction m with
    | zero =>
      refine ⟨1, ?_⟩
      rw [fusedWord, one_mul, one_smul]
      exact (antisymmetrizer_mul_of_eigen _ _ (hgeom p le_rfl) (fun i hi => hElo _ (by omega))).symm
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      obtain ⟨d, hd⟩ := heval m (by omega)
      have hsingle := s.single_top_crossing (p := p) (a := m) (by omega) hp hn (hnext m (by omega))
      change word s.T m p * P m = -(z * geometric z p) • (P (m + 1) * P m) at hsingle
      refine ⟨c * (-(z * geometric z p) * d), ?_⟩
      rw [← hleft (m + 1) hm]
      rw [fusedWord, mul_assoc (word s.T m p), hc, mul_smul_comm, ← mul_assoc (word s.T m p),
        hsingle, smul_mul_assoc, mul_smul_comm, mul_smul_comm, ← mul_assoc (F (m + 1)),
        ← mul_assoc (F (m + 1)), hFP (m + 1) hm, hd, hFE (m + 1) hm, smul_smul, smul_smul]
      simp only [mul_assoc]
  obtain ⟨c, hc⟩ := hind p le_rfl
  refine ⟨c, ?_⟩
  have hid : P p * E = E := antisymmetrizer_mul_of_eigen _ _ (hgeom p le_rfl)
    (fun i hi => hEhi _ (by omega) (by omega))
  rw [hc, hid]

private theorem antisymmetrizer_intertwines (t u : ℕ → A) (X : A) (n : ℕ)
    (h : ∀ i, i + 1 < n → t i * X = X * u i) :
    antisymmetrizer t z n * X = X * antisymmetrizer u z n := by
  have hword (a k : ℕ) (hk : a + k + 1 ≤ n) : word t a k * X = X * word u a k := by
    induction k generalizing a with
    | zero => simp
    | succ k ih =>
      rw [word_succ, word_succ, mul_assoc, ih (a + 1) (by omega), ← mul_assoc,
        h a (by omega), mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : shuffle t z n * X = X * shuffle u z n := by
      rw [shuffle, shuffle, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rw [smul_mul_assoc, mul_smul_comm, chain, chain, hword a (n - a) (by omega)]
    rw [antisymmetrizer_step, antisymmetrizer_step, smul_mul_assoc, mul_smul_comm, mul_assoc,
      ih (fun i hi => h i (by omega)) (fun a k hk => hword a k (by omega)), ← mul_assoc, hs, mul_assoc]

/-- A fused block crossing interchanges the placements of the two
antisymmetrizers. -/
theorem System.fused_top_intertwines {p : ℕ} (hp : 0 < p) (hb : p + p ≤ size + 1) :
    let P := blockProjector s.T z 0 p
    let Q := blockProjector s.T z p p
    let W := fusedWord s.T p p
    W * P = Q * W ∧ W * Q = P * W := by
  dsimp only
  constructor
  · symm
    refine antisymmetrizer_intertwines _ _ _ _ (fun i hi => ?_)
    rw [Nat.zero_add, fusedWord_top s hb (by omega) (by omega), show p + i - p = i by omega]
  · symm
    refine antisymmetrizer_intertwines _ _ _ _ (fun i hi => ?_)
    rw [Nat.zero_add, fusedWord_prefix s hp hb hi]

/-- Scaling each elementary crossing scales the block crossing by one
factor per crossing. -/
theorem fusedWord_scaled (t : ℕ → A) (r : K) (p m : ℕ) :
    fusedWord (fun i => r • t i) p m = r ^ (p * m) • fusedWord t p m := by
  induction m with
  | zero => simp [fusedWord]
  | succ m ih =>
    rw [fusedWord, fusedWord, word_scaled, ih, smul_mul_smul_comm, ← pow_add,
      Nat.mul_succ, Nat.add_comm (p * m)]

/-- In the paper's normalization, the fused braid interchanges the two
top projectors and is scalar on their joint image. -/
theorem System.original_fused_top_action (q : K) (s : System K A (q ^ 2) size)
    {p : ℕ} (hp : 0 < p) (hb : p + p ≤ size + 1)
    (hn : ∀ k < p + 1, geometric (q ^ 2) (k + 1) ≠ 0)
    (hnext : ∀ a < p, blockProjector s.T (q ^ 2) a (p + 1) = 0) :
    let P := blockProjector s.T (q ^ 2) 0 p
    let Q := blockProjector s.T (q ^ 2) p p
    let W := fusedWord (s.originalGenerator q) p p
    W * P = Q * W ∧ W * Q = P * W ∧ ∃ c : K, W * (P * Q) = c • (P * Q) := by
  dsimp only
  rw [show s.originalGenerator q = (fun i => (-q)⁻¹ • s.T i) from rfl, fusedWord_scaled]
  have h := s.fused_top_intertwines hp hb
  have hs := s.fused_top_scalar hp hb hn hnext
  dsimp only at h hs
  obtain ⟨c, hc⟩ := hs
  simp only [smul_mul_assoc, mul_smul_comm, h.1, h.2, true_and]
  exact ⟨(-q)⁻¹ ^ (p * p) * c, by rw [hc, smul_smul]⟩

end Fusion
end QuantumCharacteristicIdentities.Hecke
