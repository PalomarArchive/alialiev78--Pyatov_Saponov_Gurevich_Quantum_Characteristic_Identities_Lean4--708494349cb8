module

public import QuantumCharacteristicIdentities.StandardProjector
public import QuantumCharacteristicIdentities.MatrixNewton
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Placing a standard antisymmetrizer on the final tensor factors. -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix

variable {K ι : Type*} [Field K]

private theorem swapTensor_succ {n : ℕ} (i j : Fin n) (w : Fin (n + 1) → ι) :
    swapTensor i.succ j.succ w = Fin.cons (w 0) (swapTensor i j (Fin.tail w)) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [swapTensor_other (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
    rfl
  · by_cases hi : k = i
    · subst k
      simp [Fin.tail]
    · by_cases hj : k = j
      · subst k
        simp [Fin.tail]
      · rw [swapTensor_other (fun h => hi (Fin.succ_injective _ h))
          (fun h => hj (Fin.succ_injective _ h)), Fin.cons_succ, swapTensor_other hi hj]
        rfl

/-- Apply an operator on the tail tensor factors, leaving the first coordinate fixed. -/
def standardTailLift (n : ℕ) :
    Module.End K ((Fin n → ι) → K) →ₐ[K] Module.End K ((Fin (n + 1) → ι) → K) where
  toFun F :=
    { toFun := fun f w => F (fun v => f (Fin.cons (w 0) v)) (Fin.tail w)
      map_add' := by
        intro f g
        funext w
        exact congrFun (map_add F (fun v => f (Fin.cons (w 0) v))
          (fun v => g (Fin.cons (w 0) v))) (Fin.tail w)
      map_smul' := by
        intro c f
        funext w
        exact congrFun (map_smul F c (fun v => f (Fin.cons (w 0) v))) (Fin.tail w) }
  map_zero' := by
    apply LinearMap.ext
    intro f
    rfl
  map_add' := by
    intro F G
    apply LinearMap.ext
    intro f
    rfl
  map_one' := by
    apply LinearMap.ext
    intro f
    funext w
    change f (Fin.cons (w 0) (Fin.tail w)) = f w
    rw [Fin.cons_self_tail]
  map_mul' := by
    intro F G
    apply LinearMap.ext
    intro f
    funext w
    change F (G (fun v => f (Fin.cons (w 0) v))) (Fin.tail w) =
      F (fun v : Fin n → ι =>
        let w' : Fin (n + 1) → ι := Fin.cons (w 0) v
        G (fun u => f (Fin.cons (w' 0) u)) (Fin.tail w')) (Fin.tail w)
    simp only [Fin.cons_zero, Fin.tail_cons]
  commutes' := by
    intro c
    apply LinearMap.ext
    intro f
    funext w
    change c * f (Fin.cons (w 0) (Fin.tail w)) = c * f w
    rw [Fin.cons_self_tail]

@[simp] theorem standardTailLift_apply {n : ℕ} (F : Module.End K ((Fin n → ι) → K))
    (f : (Fin (n + 1) → ι) → K) (w : Fin (n + 1) → ι) :
    standardTailLift n F f w = F (fun v => f (Fin.cons (w 0) v)) (Fin.tail w) := rfl

variable [LinearOrder ι]

/-- The lift of an adjacent operator moves both placements by one position. -/
theorem standardTailLift_adjacent (q : K) (n i : ℕ) :
    standardTailLift n (standardAdjacent (ι := ι) q n i) =
      standardAdjacent q (n + 1) (i + 1) := by
  by_cases hi : i + 1 < n
  · rw [standardAdjacent, standardAdjacent, dite_eq_left hi,
      dite_eq_left (show i + 1 + 1 < n + 1 by omega)]
    apply LinearMap.ext
    intro f
    funext w
    let a : Fin n := ⟨i, by omega⟩
    let b : Fin n := ⟨i + 1, hi⟩
    change standardTailLift n (standardLeg q a b) f w = standardLeg q a.succ b.succ f w
    simp only [standardTailLift_apply, standardLeg_apply, Fin.tail, swapTensor_succ,
      Fin.cons_self_tail]
  · rw [standardAdjacent, standardAdjacent, dite_eq_right hi,
      dite_eq_right (show ¬i + 1 + 1 < n + 1 by omega), map_one]

theorem standardTailLift_antisymmetrizer (q : K) (n : ℕ) :
    standardTailLift n (standardProjector (ι := ι) q n) =
      Hecke.paperProjector (fun i => standardAdjacent q (n + 1) (i + 1)) q n := by
  unfold standardProjector Hecke.paperProjector
  rw [Hecke.antisymmetrizer_map]
  congr 1
  funext i
  rw [map_smul, standardTailLift_adjacent]

variable [Fintype ι]

private theorem standardTailLift_toMatrix_apply {n : ℕ} (F : Module.End K ((Fin n → ι) → K))
    (a b : ι) (v w : Fin n → ι) :
    LinearMap.toMatrixAlgEquiv' (standardTailLift n F) (Fin.cons a v) (Fin.cons b w) =
      if a = b then LinearMap.toMatrixAlgEquiv' F v w else 0 := by
  rw [LinearMap.toMatrixAlgEquiv'_apply, standardTailLift_apply, Fin.cons_zero, Fin.tail_cons]
  by_cases h : a = b
  · have hsingle : (fun u : Fin n → ι => Pi.single (M := fun _ : Fin (n + 1) → ι => K) (Fin.cons b w) 1 (Fin.cons a u)) =
        Pi.single w 1 := by
      funext u
      simp [Pi.single_apply, Fin.cons_inj, h]
    rw [hsingle, ite_eq_left h, LinearMap.toMatrixAlgEquiv'_apply]
  · have hsingle : (fun u : Fin n → ι => Pi.single (M := fun _ : Fin (n + 1) → ι => K) (Fin.cons b w) 1 (Fin.cons a u)) = 0 := by
      funext u
      simp [h]
    rw [hsingle, ite_eq_right h, map_zero]
    rfl

/-- Separate the first two coordinates of an extended standard tensor power. -/
def standardExtendedWordEquiv (n : ℕ) :
    Trace.TripleIndex (Fin (n + 1)) (Fin n → Fin (n + 1)) ≃ (Fin (n + 2) → Fin (n + 1)) :=
  (Equiv.prodCongr (Equiv.refl _)
    (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (n + 1)))).trans
      (Fin.consEquiv (fun _ : Fin (n + 2) => Fin (n + 1)))

/-- Matrix coordinates with the same product indexing as the first-leg trace. -/
def standardExtendedMatrix (n : ℕ) :
    Module.End K ((Fin (n + 2) → Fin (n + 1)) → K) ≃ₐ[K]
      Matrix (Trace.TripleIndex (Fin (n + 1)) (Fin n → Fin (n + 1)))
        (Trace.TripleIndex (Fin (n + 1)) (Fin n → Fin (n + 1))) K :=
  LinearMap.toMatrixAlgEquiv'.trans (Matrix.reindexAlgEquiv K K (standardExtendedWordEquiv n).symm)

theorem standardExtendedMatrix_apply (n : ℕ)
    (F : Module.End K ((Fin (n + 2) → Fin (n + 1)) → K))
    (a b : Trace.TripleIndex (Fin (n + 1)) (Fin n → Fin (n + 1))) :
    standardExtendedMatrix n F a b = LinearMap.toMatrixAlgEquiv' F
      (Fin.cons a.1 (Fin.cons a.2.1 a.2.2)) (Fin.cons b.1 (Fin.cons b.2.1 b.2.2)) := rfl

/-- The top projector on the final legs is obtained by first contracting
with the Levi-Civita covector and then inserting the Levi-Civita tensor. -/
theorem standardExtendedMatrix_shifted_projector (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    standardExtendedMatrix n
      (Hecke.paperProjector (fun i => standardAdjacent q (n + 2) (i + 1)) q (n + 1)) =
      Trace.insertTop (fun a : Fin (n + 1) × (Fin n → Fin (n + 1)) =>
        tensorEpsilon q (Fin.cons a.1 a.2)) *
      Trace.removeTop (fun a : Fin (n + 1) × (Fin n → Fin (n + 1)) =>
        tensorEpsilonCovector q (n + 1) (Fin.cons a.1 a.2)) := by
  rw [← standardTailLift_antisymmetrizer]
  ext a b
  rw [standardExtendedMatrix_apply, standardTailLift_toMatrix_apply,
    standardProjector_top_toMatrix q hq (n + 1) hdiag hn, Matrix.mul_apply]
  simp [Trace.insertTop, Trace.removeTop, standardTopSignProjector, vecMulVec_apply, ite_mul,
    mul_ite, eq_comm]

/-- The standard Hecke system on one extra leg in first-leg trace coordinates. -/
def standardExtendedSystem (q : K) (hq : q ≠ 0) (n : ℕ) :
    Hecke.System K (Matrix (Trace.TripleIndex (Fin (n + 1)) (Fin n → Fin (n + 1)))
      (Trace.TripleIndex (Fin (n + 1)) (Fin n → Fin (n + 1))) K) (q ^ 2) (n + 1) :=
  let s := standardSystem (ι := Fin (n + 1)) q hq (n + 2)
  { T := fun i => standardExtendedMatrix n (s.T i)
    quadratic := by
      intro i hi
      rw [← map_mul, s.quadratic i hi, map_add, map_smul, map_smul, map_one]
    braid := by
      intro i hi
      simp only [← map_mul, s.braid i hi]
    distant := by
      intro i j hij hj
      exact (s.distant i j hij hj).map (standardExtendedMatrix n).toAlgHom }

theorem standardExtendedSystem_shifted_projector (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    Hecke.antisymmetrizer ((standardExtendedSystem q hq n).shift 1).T (q ^ 2) (n + 1) =
      Trace.insertTop (fun a : Fin (n + 1) × (Fin n → Fin (n + 1)) =>
        tensorEpsilon q (Fin.cons a.1 a.2)) *
      Trace.removeTop (fun a : Fin (n + 1) × (Fin n → Fin (n + 1)) =>
        tensorEpsilonCovector q (n + 1) (Fin.cons a.1 a.2)) := by
  rw [← standardExtendedMatrix_shifted_projector q hq n hdiag hn]
  let f := (standardExtendedMatrix (K := K) n).toAlgHom
  let t := fun i => (-q) • standardAdjacent (ι := Fin (n + 1)) q (n + 2) (i + 1)
  change _ = f (Hecke.antisymmetrizer t (q ^ 2) (n + 1))
  rw [Hecke.antisymmetrizer_map f]
  congr 1
  funext i
  change f ((-q) • standardAdjacent q (n + 2) (1 + i)) =
    f ((-q) • standardAdjacent q (n + 2) (i + 1))
  rw [Nat.add_comm 1 i]

theorem standardExtendedSystem_next_zero (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 2, qInteger q (k + 1) ≠ 0) :
    Hecke.antisymmetrizer (standardExtendedSystem q hq n).T (q ^ 2) (n + 2) = 0 := by
  let f := (standardExtendedMatrix (K := K) n).toAlgHom
  let t := fun i => (-q) • standardAdjacent (ι := Fin (n + 1)) q (n + 2) i
  have h := congrArg f (standardProjector_next_zero q hq (n + 1) hdiag hn)
  change f (Hecke.antisymmetrizer t (q ^ 2) (n + 2)) = f 0 at h
  rw [Hecke.antisymmetrizer_map f, map_zero] at h
  exact h

omit [LinearOrder ι] [Fintype ι] in
private theorem swapTensor_firstTwo {n : ℕ} (a b : ι) (v : Fin n → ι) :
    swapTensor (0 : Fin (n + 2)) (Fin.succ (0 : Fin (n + 1)))
      (Fin.cons a (Fin.cons b v)) = Fin.cons b (Fin.cons a v) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [swapTensor_other (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))]
      simp

/-- The first adjacent operator is the first-two-leg braid matrix used
in the partial-trace compression. -/
theorem standardExtendedMatrix_first (q : K) (n : ℕ) :
    standardExtendedMatrix n (standardAdjacent q (n + 2) 0) =
      Trace.firstTwo (J := Fin n → Fin (n + 1)) (standardR q) := by
  ext a b
  rw [standardExtendedMatrix_apply, LinearMap.toMatrixAlgEquiv'_apply, standardAdjacent,
    dite_eq_left (show 0 + 1 < n + 2 by omega)]
  change standardLeg q (0 : Fin (n + 2)) (Fin.succ (0 : Fin (n + 1))) _
    (Fin.cons a.1 (Fin.cons a.2.1 a.2.2)) = _
  rw [standardLeg_apply, swapTensor_firstTwo]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have single (x y : Fin (n + 1)) (z : Fin n → Fin (n + 1)) :
      Pi.single (M := fun _ : Fin (n + 2) → Fin (n + 1) => K)
        (Fin.cons b.1 (Fin.cons b.2.1 b.2.2)) 1 (Fin.cons x (Fin.cons y z)) =
        if x = b.1 ∧ y = b.2.1 ∧ z = b.2.2 then 1 else 0 := by
    simp [Pi.single_apply, Fin.cons_inj]
  rw [single, single]
  unfold Trace.firstTwo
  rw [standardR_apply]
  by_cases htail : a.2.2 = b.2.2
  · simp only [htail, and_true, ite_true, Prod.mk.injEq]
    by_cases hs : a.2.1 = b.1 ∧ a.1 = b.2.1
    · have hswap : a.1 = b.2.1 ∧ a.2.1 = b.1 := And.symm hs
      rw [ite_eq_left hswap, ite_eq_left hs, mul_one, hs.1, hs.2]
      congr 1
      · simp [StandardBraid.swapWeight, eq_comm]
      · by_cases h : b.1 = b.2.1
        · simp [StandardBraid.diagWeight, h]
        · simp [StandardBraid.diagWeight, h, Ne.symm h]
    · have hswap : ¬(a.1 = b.2.1 ∧ a.2.1 = b.1) := fun h => hs (And.symm h)
      rw [ite_eq_right hs, ite_eq_right hswap, mul_zero, zero_add, zero_add]
      by_cases he : a.1 = b.1 ∧ a.2.1 = b.2.1
      · rw [ite_eq_left he, ite_eq_left he, mul_one, he.1, he.2]
        rfl
      · simp [he]
  · simp [htail]

theorem standardExtendedSystem_first (q : K) (hq : q ≠ 0) (n : ℕ) :
    (standardExtendedSystem q hq n).originalGenerator q 0 =
      Trace.firstTwo (J := Fin n → Fin (n + 1)) (standardR q) := by
  change (-q)⁻¹ • standardExtendedMatrix n ((-q) • standardAdjacent q (n + 2) 0) = _
  rw [map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul,
    standardExtendedMatrix_first]

/-- The standard braid realizes the first-leg Markov compression through
the vanishing of its next recursive antisymmetrizer. -/
theorem standardExtended_firstCompression (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0)
    (hweight : ∀ k, 0 < k → k ≤ n + 2 → newtonWeight q k ≠ 0) :
    let P := Trace.insertTop (fun a : Fin (n + 1) × (Fin n → Fin (n + 1)) =>
      tensorEpsilon q (Fin.cons a.1 a.2)) *
      Trace.removeTop (fun a : Fin (n + 1) × (Fin n → Fin (n + 1)) =>
        tensorEpsilonCovector q (n + 1) (Fin.cons a.1 a.2))
    P * Trace.firstTwo (standardR q) * P = (q / newtonWeight q (n + 1)) • P := by
  have hn (k : ℕ) (hk : k < n + 2) : qInteger q (k + 1) ≠ 0 := by
    unfold qInteger
    exact mul_ne_zero (pow_ne_zero _ hq) (hweight _ (by omega) (by omega))
  exact firstCompression_of_vanishing hq n (standardExtendedSystem q hq n) (standardR q) _ _
    (standardExtendedSystem_first q hq n)
    (standardExtendedSystem_shifted_projector q hq n hdiag (fun k hk => hn k (by omega)))
    (standardExtendedSystem_next_zero q hq n hdiag hn) hweight

end QuantumCharacteristicIdentities
