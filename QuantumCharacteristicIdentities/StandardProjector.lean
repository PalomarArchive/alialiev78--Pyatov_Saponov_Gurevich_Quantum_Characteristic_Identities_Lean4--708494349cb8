module

public import QuantumCharacteristicIdentities.StandardLegs
public import QuantumCharacteristicIdentities.EpsilonNormalization
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The rank-one top antisymmetrizer and the vanishing next antisymmetrizer
for the standard braid of Pyatov–Saponov and Gurevich–Pyatov–Saponov. -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix StandardBraid

variable {ι K : Type*}

private theorem pairWord_left {n : ℕ} {pre tail : List ι}
    (hlen : pre.length + tail.length + 2 = n) (a b : ι) :
    wordToTensor (pre ++ a :: b :: tail) (wordPair_length hlen a b)
      ⟨pre.length, by omega⟩ = a := by
  change (pre ++ a :: b :: tail)[pre.length]'(by simp) = a
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]

private theorem pairWord_right {n : ℕ} {pre tail : List ι}
    (hlen : pre.length + tail.length + 2 = n) (a b : ι) :
    wordToTensor (pre ++ a :: b :: tail) (wordPair_length hlen a b)
      ⟨pre.length + 1, by omega⟩ = b := by
  change (pre ++ a :: b :: tail)[pre.length + 1]'(by simp) = b
  have he : pre.length.succ - pre.length = 1 := by omega
  simp only [List.getElem_append_right (Nat.le_succ _), he, List.getElem_cons_succ,
    List.getElem_cons_zero]

private theorem pairWord_swap {n : ℕ} {pre tail : List ι}
    (hlen : pre.length + tail.length + 2 = n) (a b : ι) :
    swapTensor ⟨pre.length, by omega⟩ ⟨pre.length + 1, by omega⟩
      (wordToTensor (pre ++ a :: b :: tail) (wordPair_length hlen a b)) =
      wordToTensor (pre ++ b :: a :: tail) (wordPair_length hlen b a) := by
  funext i
  by_cases h0 : i.val = pre.length
  · have he : i = (⟨pre.length, by omega⟩ : Fin n) := Fin.ext h0
    rw [he, swapTensor_left, pairWord_right hlen, pairWord_left hlen]
  by_cases h1 : i.val = pre.length + 1
  · have he : i = (⟨pre.length + 1, by omega⟩ : Fin n) := Fin.ext h1
    rw [he, swapTensor_right, pairWord_left hlen, pairWord_right hlen]
  rw [swapTensor_other (fun e => h0 (congrArg Fin.val e))
    (fun e => h1 (congrArg Fin.val e))]
  change (pre ++ a :: b :: tail)[i.val]'(by rw [wordPair_length hlen a b]; exact i.isLt) =
    (pre ++ b :: a :: tail)[i.val]'(by rw [wordPair_length hlen b a]; exact i.isLt)
  by_cases hp : i.val < pre.length
  · rw [List.getElem_append_left hp, List.getElem_append_left hp]
  · have hle : pre.length ≤ i.val := by omega
    rw [List.getElem_append_right hle, List.getElem_append_right hle]
    obtain ⟨offset, he⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i.val - pre.length by omega)
    have hb : i.val - pre.length = offset + 2 := by omega
    simp only [hb, List.getElem_cons_succ]

private theorem list_decompose_pair (l : List ι) (i : ℕ) (hi : i + 1 < l.length) :
    ∃ pre a b tail, pre.length = i ∧ l = pre ++ a :: b :: tail := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => simp at hi
      | cons a l =>
          cases l with
          | nil => simp at hi
          | cons b tail => exact ⟨[], a, b, tail, rfl, rfl⟩
  | succ i ih =>
      cases l with
      | nil => simp at hi
      | cons head l =>
          have hl' : i + 1 < l.length := by
            rw [List.length_cons] at hi
            omega
          obtain ⟨pre, a, b, tail, hp, hl⟩ := ih l hl'
          exact ⟨head :: pre, a, b, tail, congrArg Nat.succ hp, congrArg (head :: ·) hl⟩

variable [LinearOrder ι] [Fintype ι] [Field K]

private theorem standardAdjacent_pairWord {n : ℕ} (q : K) (f : (Fin n → ι) → K)
    (pre tail : List ι) (hlen : pre.length + tail.length + 2 = n) (a b : ι) :
    standardAdjacent q n pre.length f
      (wordToTensor (pre ++ a :: b :: tail) (wordPair_length hlen a b)) =
      (standardR q).mulVec (tensorPairSlice f pre tail hlen) (a, b) := by
  rw [standardAdjacent, dite_eq_left (show pre.length + 1 < n by omega), standardLeg_apply,
    pairWord_left hlen, pairWord_right hlen, pairWord_swap hlen, standardR_mulVec_apply]
  by_cases hab : a = b
  · subst b
    simp [swapWeight, diagWeight, tensorPairSlice]
  · by_cases hlt : a < b <;> simp [swapWeight, diagWeight, tensorPairSlice, hab, hlt]

/-- The pair-slice description of the sign eigenspace agrees with the
simultaneous sign eigenspace of the adjacent tensor operators. -/
theorem standardTensorSignEigenvector_iff_adjacent {n : ℕ} (q : K) (f : (Fin n → ι) → K) :
    StandardTensorSignEigenvector q f ↔
      ∀ i, i + 1 < n → standardAdjacent q n i f = (-q⁻¹) • f := by
  constructor
  · intro hf i hi
    funext w
    obtain ⟨pre, a, b, tail, hp, hw⟩ :=
      list_decompose_pair (List.ofFn w) i (by simpa using hi)
    have hlen : pre.length + tail.length + 2 = n := by
      have hl := congrArg List.length hw
      simp only [List.length_ofFn, List.length_append, List.length_cons] at hl
      omega
    have he : wordToTensor (pre ++ a :: b :: tail) (wordPair_length hlen a b) = w := by
      apply List.ofFn_injective
      rw [ofFn_wordToTensor]
      exact hw.symm
    rw [← hp, ← he, standardAdjacent_pairWord]
    exact congrFun (hf pre tail hlen) (a,b)
  · intro hf pre tail hlen
    funext ⟨a, b⟩
    rw [← standardAdjacent_pairWord]
    exact congrFun (hf pre.length (by omega))
      (wordToTensor (pre ++ a :: b :: tail) (wordPair_length hlen a b))

/-- Apply the shuffle recursion to a vector fixed by each normalized generator. -/
private theorem antisymmetrizer_apply_of_eigen {V : Type*} [AddCommGroup V] [Module K V]
    (t : ℕ → Module.End K V) (z : K) {n : ℕ} {x : V}
    (hn : ∀ k < n, Hecke.geometric z (k + 1) ≠ 0) (hx : ∀ i, i + 1 < n → t i x = x) :
    Hecke.antisymmetrizer t z n x = x := by
  have word_fixed {a k : ℕ} (h : ∀ i, a ≤ i → i < a + k → t i x = x) :
      Hecke.word t a k x = x := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Hecke.word_succ, Module.End.mul_apply,
        ih (fun i ha hb => h i (by omega) (by omega)), h a le_rfl (by omega)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Hecke.antisymmetrizer_step, LinearMap.smul_apply, Module.End.mul_apply,
      ih (fun k hk => hn k (by omega)) (fun i hi => hx i (by omega)), Hecke.shuffle,
      LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    have he : ∑ a ∈ Finset.range (n + 1), z ^ a • Hecke.chain t a n x =
        ∑ a ∈ Finset.range (n + 1), z ^ a • x := by
      apply Finset.sum_congr rfl
      intro a ha
      apply congrArg (fun y : V => z ^ a • y)
      exact word_fixed (fun i hai hin => hx i (by omega))
    rw [he, ← Finset.sum_smul, ← Hecke.geometric, smul_smul,
      inv_mul_cancel₀ (hn n (by omega)), one_smul]

/-- The recursive quantum antisymmetrizer for the concrete standard braid. -/
def standardProjector (q : K) (n : ℕ) : Module.End K ((Fin n → ι) → K) :=
  Hecke.paperProjector (standardAdjacent q n) q n

/-- The image of the recursive antisymmetrizer is the concrete sign eigenspace. -/
theorem standardProjector_range (q : K) (hq : q ≠ 0) (n : ℕ)
    (hn : ∀ k < n, qInteger q (k + 1) ≠ 0) :
    LinearMap.range (standardProjector (ι := ι) q n) = standardSignSpace q n := by
  let s := standardSystem (ι := ι) q hq n
  have hg (k : ℕ) (hk : k < n) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [Hecke.geometric, ← qInteger_succ_mul_pow q hq k]
    exact mul_ne_zero (hn k hk) (pow_ne_zero _ hq)
  have hgenerator (i : ℕ) : s.originalGenerator q i = standardAdjacent q n i := by
    unfold s standardSystem
    rw [Hecke.System.ofBraid_originalGenerator]
  have hprojector : standardProjector (ι := ι) q n = Hecke.antisymmetrizer s.T (q ^ 2) n :=
    rfl
  apply Submodule.ext
  intro f
  change f ∈ LinearMap.range _ ↔ StandardTensorSignEigenvector q f
  rw [standardTensorSignEigenvector_iff_adjacent]
  constructor
  · rintro ⟨g, rfl⟩ i hi
    have he := (s.paper_eigen q (n := n) (i := i) (by omega) hi hg).1
    rw [hgenerator, ← hprojector] at he
    exact DFunLike.congr_fun he g
  · intro hf
    refine ⟨f, ?_⟩
    rw [hprojector]
    apply antisymmetrizer_apply_of_eigen s.T (q ^ 2) hg
    intro i hi
    rw [← s.smul_originalGenerator q hq i, LinearMap.smul_apply, hgenerator, hf i hi,
      smul_smul, neg_mul_neg, mul_inv_cancel₀ hq, one_smul]

/-- The standard top antisymmetrizer has rank one. -/
theorem standardProjector_top_rank (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n, qInteger q (k + 1) ≠ 0) :
    Module.finrank K (LinearMap.range (standardProjector (ι := Fin n) q n)) = 1 := by
  rw [standardProjector_range q hq n hn]
  exact standardTopSign_finrank n hq hdiag

/-- One degree above the top, the standard antisymmetrizer vanishes. -/
theorem standardProjector_next_zero (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n + 1, qInteger q (k + 1) ≠ 0) :
    standardProjector (ι := Fin n) q (n + 1) = 0 := by
  apply LinearMap.ext
  intro f
  have hf := LinearMap.mem_range_self (standardProjector (ι := Fin n) q (n + 1)) f
  rw [standardProjector_range q hq (n + 1) hn, standardNextSign_eq_bot n hq hdiag,
    Submodule.mem_bot] at hf
  exact hf

private theorem standardLeg_dotProduct {n : ℕ} (q : K) (i j : Fin n)
    (f g : (Fin n → ι) → K) :
    standardLeg q i j f ⬝ᵥ g = f ⬝ᵥ standardLeg q i j g := by
  let swap : (Fin n → ι) ≃ (Fin n → ι) :=
    ⟨swapTensor i j, swapTensor i j, swapTensor_twice i j, swapTensor_twice i j⟩
  simp only [dotProduct, standardLeg_apply, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Equiv.sum_comp swap (fun w => swapWeight q (w i) (w j) * f (swapTensor i j w) * g w)]
    apply Finset.sum_congr rfl
    intro w _
    change swapWeight q ((swapTensor i j w) i) ((swapTensor i j w) j) *
        f (swapTensor i j (swapTensor i j w)) * g (swapTensor i j w) =
      f w * (swapWeight q (w i) (w j) * g (swapTensor i j w))
    simp only [swapTensor_left, swapTensor_right, swapTensor_twice]
    rw [show swapWeight q (w j) (w i) = swapWeight q (w i) (w j) by simp [swapWeight, eq_comm]]
    ac_rfl
  · apply Finset.sum_congr rfl
    intro w _
    ac_rfl

private theorem standardAdjacent_dotProduct {n : ℕ} (q : K) (i : ℕ) (hi : i + 1 < n)
    (f g : (Fin n → ι) → K) :
    standardAdjacent q n i f ⬝ᵥ g = f ⬝ᵥ standardAdjacent q n i g := by
  rw [standardAdjacent, dite_eq_left hi]
  exact standardLeg_dotProduct q _ _ f g

/-- The top recursive projector equals the outer product of the normalized
contravariant and covariant standard Levi-Civita tensors. -/
theorem standardProjector_top_eq_outer (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n, qInteger q (k + 1) ≠ 0) :
    standardProjector (ι := Fin n) q n = (standardTopSignProjector q n).mulVecLin := by
  let e := tensorEpsilon (ι := Fin n) (n := n) q
  let c := tensorEpsilonCovector q n
  let p := standardProjector (ι := Fin n) q n
  let outer := (standardTopSignProjector q n).mulVecLin
  let t (i : ℕ) := (-q) • standardAdjacent (ι := Fin n) q n i
  have hg (k : ℕ) (hk : k < n) : Hecke.geometric (q ^ 2) (k + 1) ≠ 0 := by
    rw [Hecke.geometric, ← qInteger_succ_mul_pow q hq k]
    exact mul_ne_zero (hn k hk) (pow_ne_zero _ hq)
  have hpair : c ⬝ᵥ e = 1 :=
    tensorEpsilonCovector_pairing q n (tensorEpsilonSquaredNorm_ne_zero q hq n hn)
  have houter (f) : outer f = (c ⬝ᵥ f) • e := by
    change vecMulVec e c *ᵥ f = (c ⬝ᵥ f) • e
    rw [vecMulVec_mulVec]
    funext w
    exact mul_comm _ _
  have he (i : ℕ) (hi : i + 1 < n) : t i e = e := by
    have hsign := ((standardTensorSignEigenvector_iff_adjacent q e).mp
      (tensorEpsilon_standardSignEigenvector hq n)) i hi
    change ((-q) • standardAdjacent q n i) e = e
    rw [LinearMap.smul_apply, hsign, smul_smul, neg_mul_neg, mul_inv_cancel₀ hq, one_smul]
  have hc (i : ℕ) (hi : i + 1 < n) : t i c = c := by
    change t i ((tensorEpsilonSquaredNorm q n)⁻¹ • e) = _
    rw [map_smul, he i hi]
    rfl
  have hright (i : ℕ) (hi : i + 1 < n) : outer * t i = outer := by
    apply LinearMap.ext
    intro f
    rw [Module.End.mul_apply, houter, houter]
    congr 1
    calc
      c ⬝ᵥ t i f = t i c ⬝ᵥ f := by
        change c ⬝ᵥ ((-q) • standardAdjacent q n i f) =
          ((-q) • standardAdjacent q n i c) ⬝ᵥ f
        rw [dotProduct_smul, smul_dotProduct, standardAdjacent_dotProduct q i hi]
      _ = _ := by rw [hc i hi]
  have hinv : outer * p = outer :=
    Hecke.mul_antisymmetrizer_of_eigen t (q ^ 2) hg hright
  change p = outer
  rw [← hinv]
  apply LinearMap.ext
  intro f
  have hf : p f ∈ standardSignSpace (ι := Fin n) q n := by
    rw [← standardProjector_range q hq n hn]
    exact LinearMap.mem_range_self p f
  have hline : p f = (p f id) • e := by
    funext w
    change p f w = p f id * e w
    rw [mul_comm]
    exact standardTensor_top_sign_line hq hdiag hf w
  have hy : outer (p f) = p f := by
    calc
      outer (p f) = outer ((p f id) • e) := congrArg outer hline
      _ = (p f id) • e := by
        rw [houter, dotProduct_smul, hpair, smul_eq_mul, mul_one]
      _ = p f := hline.symm
  exact hy.symm

/-- Matrix coordinates for the explicit outer-product formula. -/
theorem standardProjector_top_toMatrix (q : K) (hq : q ≠ 0) (n : ℕ)
    (hdiag : q + q⁻¹ ≠ 0) (hn : ∀ k < n, qInteger q (k + 1) ≠ 0) :
    LinearMap.toMatrixAlgEquiv' (standardProjector (ι := Fin n) q n) =
      standardTopSignProjector q n := by
  rw [standardProjector_top_eq_outer q hq n hdiag hn]
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

end QuantumCharacteristicIdentities
