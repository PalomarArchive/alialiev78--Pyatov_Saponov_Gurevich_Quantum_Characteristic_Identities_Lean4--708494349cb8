module

public import QuantumCharacteristicIdentities.StandardCenterCorners
public import QuantumCharacteristicIdentities.StandardCenterLocalization

/-! # Specialization of the central coefficients along terminal corners

The rank-lowering quotient preserves normalized positive power sums and,
by Newton's identities, the corresponding initial characteristic minors.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardCorner

open scoped BigOperators Polynomial

noncomputable section

variable {K A B : Type*} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]

/-- The final `m` coordinates of `Fin (n + m)`, with their original order. -/
def tailEmbedding (n m : ℕ) : Fin m ↪o Fin (n + m) :=
  OrderEmbedding.ofStrictMono (Fin.natAdd n) fun i j hij => by
    change n + i.val < n + j.val
    exact Nat.add_lt_add_left hij n

@[simp] theorem tailEmbedding_val (n m : ℕ) (i : Fin m) :
    (tailEmbedding n m i).val = n + i.val := rfl

theorem lt_tailEmbedding_of_not_mem (n m : ℕ) (i : Fin m) (j : Fin (n + m))
    (hj : j ∉ Set.range (tailEmbedding n m)) : j < tailEmbedding n m i := by
  have h : j.val < n := by
    by_contra! hn
    apply hj
    refine ⟨⟨j.val - n, by have := j.isLt; omega⟩, Fin.ext ?_⟩
    change n + (j.val - n) = j.val
    omega
  change j.val < n + i.val
  omega

/-- Set all generators outside the terminal block to zero. -/
def specialize (q : K) (n m : ℕ) :
    Reflection.Algebra (standardR (ι := Fin (n + m)) q) →ₐ[K]
      Reflection.Algebra (standardR (ι := Fin m) q) :=
  Reflection.lift (standardR q) (pad (tailEmbedding n m).toEmbedding (Reflection.generators (standardR q)))
    (pad_satisfies (tailEmbedding n m) q _ (Reflection.generators_satisfy (standardR q))
      (lt_tailEmbedding_of_not_mem n m))

@[simp] theorem specialize_generators (q : K) (n m : ℕ) (i j : Fin (n + m)) :
    specialize q n m (Reflection.generators (standardR q) i j) =
      pad (tailEmbedding n m).toEmbedding (Reflection.generators (standardR q)) i j :=
  Reflection.lift_generators _ _ _ _ _

theorem specialize_surjective (q : K) (n m : ℕ) : Function.Surjective (specialize q n m) := by
  intro z
  obtain ⟨a, rfl⟩ : ∃ a, Reflection.quotientHom (standardR (ι := Fin m) q) a = z :=
    (Reflection.congruence (standardR q)).mkₐ_surjective z
  induction a using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap K _ r, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | grade1 ij =>
    refine ⟨Reflection.generators (standardR q) (tailEmbedding n m ij.1) (tailEmbedding n m ij.2), ?_⟩
    rw [specialize_generators]
    exact pad_apply_image (tailEmbedding n m).toEmbedding _ _ _
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩

/-- The quotient restricts to a homomorphism of centers, since it is surjective. -/
def specializeCenter (q : K) (n m : ℕ) :
    Subalgebra.center K (Reflection.Algebra (standardR (ι := Fin (n + m)) q)) →ₐ[K]
      Subalgebra.center K (Reflection.Algebra (standardR (ι := Fin m) q)) :=
  ((specialize q n m).comp (Subalgebra.center K _).val).codRestrict _ fun z => by
    apply Subalgebra.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := specialize_surjective q n m y
    simpa only [AlgHom.comp_apply, Subalgebra.val_apply, map_mul] using
      congrArg (specialize q n m) (Subalgebra.mem_center_iff.mp z.property x)

private theorem powerSum_diagonal {q : K} (hq : q ≠ 0) {m : ℕ}
    (L : Matrix (Fin m) (Fin m) A) (k : ℕ) :
    standardPowerSum1995 q L k =
      ∑ i : Fin m, algebraMap K A (q ^ (2 * (i.val : ℤ) - 2 * (m : ℤ) + 2)) * (L ^ k) i i := by
  rw [standardPowerSum1995, standardTrace1995, Trace.weighted_diagonal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← map_mul, standardDEntry, ← zpow_add₀ hq]
  congr 3
  ring

private theorem powerSum_pad {q : K} (hq : q ≠ 0) (n m : ℕ)
    (L : Matrix (Fin m) (Fin m) A) {k : ℕ} (hk : 0 < k) :
    standardPowerSum1995 q (pad (tailEmbedding n m).toEmbedding L) k = standardPowerSum1995 q L k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [powerSum_diagonal hq, powerSum_diagonal hq, ← pad_pow_succ]
  rw [sum_eq_sum_image_of_zero (tailEmbedding n m).toEmbedding _ (fun j hj => by
    rw [pad_apply_row _ _ _ _ hj, mul_zero])]
  apply Finset.sum_congr rfl
  intro i _
  rw [pad_apply_image]
  change algebraMap K A (q ^ (2 * (((tailEmbedding n m i).val : ℕ) : ℤ) -
    2 * ((n + m : ℕ) : ℤ) + 2)) * _ = _
  congr 3
  simp only [tailEmbedding_val, Nat.cast_add]
  ring

private theorem powerSum_map {q : K} (hq : q ≠ 0) {m : ℕ}
    (L : Matrix (Fin m) (Fin m) A) (f : A →ₐ[K] B) (k : ℕ) :
    f (standardPowerSum1995 q L k) = standardPowerSum1995 q (L.map f) k := by
  rw [powerSum_diagonal hq, powerSum_diagonal hq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, f.commutes]
  exact congrArg (algebraMap K B _ * ·) (congrFun (congrFun (Matrix.map_pow L f.toRingHom k) i) i)

/-- Every positive normalized power sum descends to its smaller-rank counterpart. -/
theorem specialize_powerSum {q : K} (hq : q ≠ 0) (n m : ℕ) {k : ℕ} (hk : 0 < k) :
    specialize q n m (standardPowerSum1995 q (Reflection.generators (standardR q)) k) =
      standardPowerSum1995 q (Reflection.generators (standardR q)) k := by
  rw [powerSum_map hq]
  have h : (Reflection.generators (standardR q)).map (specialize q n m) =
      pad (tailEmbedding n m).toEmbedding (Reflection.generators (standardR q)) :=
    Matrix.ext (specialize_generators q n m)
  rw [h, powerSum_pad hq n m _ hk]

private theorem newton_map {q : K} (f : A →ₐ[K] B) (s σ : ℕ → A) {k : ℕ}
    (h : QuantumNewton q s σ k) : QuantumNewton q (f ∘ s) (f ∘ σ) k := by
  have hh := congrArg f h
  simpa only [QuantumNewton, Function.comp_apply, map_zero, map_add, map_sum, map_smul, map_mul] using hh

private theorem newton_minor_unique (q : K) (p : ℕ) (s t σ τ : ℕ → A)
    (h0 : σ 0 = τ 0) (hweight : ∀ k, 0 < k → k ≤ p → newtonWeight q k ≠ 0)
    (hpowers : ∀ k, 0 < k → k ≤ p → s k = t k)
    (hs : ∀ k, 0 < k → k ≤ p → QuantumNewton q s σ k)
    (ht : ∀ k, 0 < k → k ≤ p → QuantumNewton q t τ k)
    (k : ℕ) (hk : k ≤ p) : σ k = τ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hzero : k = 0
    · simpa [hzero] using h0
    have hk0 : 0 < k := Nat.pos_of_ne_zero hzero
    have hleft := (quantumNewton_iff_leading_minor q s σ k).mp (hs k hk0 hk)
    have hright := (quantumNewton_iff_leading_minor q t τ k).mp (ht k hk0 hk)
    have hsum : (∑ j ∈ Finset.range k, ((-1 : K) ^ (k - j)) • (s (k - j) * σ j)) =
        ∑ j ∈ Finset.range k, ((-1 : K) ^ (k - j)) • (t (k - j) * τ j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk := Finset.mem_range.mp hj
      rw [hpowers _ (by omega) (by omega), ih j hjk (by omega)]
    rw [hsum] at hleft
    have hmul : newtonWeight q k • σ k = newtonWeight q k • τ k :=
      add_right_cancel (hleft.trans hright.symm)
    have hmul' := congrArg ((newtonWeight q k)⁻¹ • · : A → A) hmul
    simpa only [smul_smul, inv_mul_cancel₀ (hweight k hk0 hk), one_smul] using hmul'

/-- Every characteristic minor of degree at most the smaller rank descends
to the corresponding minor under the terminal-corner quotient. -/
theorem specialize_minor {q : K} (hq : q ≠ 0) (n m : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + m + 1 → newtonWeight q k ≠ 0)
    {k : ℕ} (hk : k ≤ m + 1) :
    specialize q n (m + 1) (standardMinor1995 q (n + m)
      (standardMatrixWord q (n + m) (Reflection.generators (standardR q))) k) =
    standardMinor1995 q m (standardMatrixWord q m (Reflection.generators (standardR q))) k := by
  let L := Reflection.generators (standardR (ι := Fin (n + m + 1)) q)
  let M := Reflection.generators (standardR (ι := Fin (m + 1)) q)
  let f := specialize q n (m + 1)
  have hw' : ∀ k, 0 < k → k ≤ m + 1 → newtonWeight q k ≠ 0 := fun j hj hjm => hw j hj (by omega)
  exact newton_minor_unique q (m + 1) (f ∘ standardPowerSum1995 q L)
    (standardPowerSum1995 q M) (f ∘ standardMinor1995 q (n + m) (standardMatrixWord q (n + m) L))
    (standardMinor1995 q m (standardMatrixWord q m M)) (map_one f) hw'
    (fun j hj _ => specialize_powerSum hq n (m + 1) hj)
    (fun j hj hjm => newton_map f _ _ (standardMatrixQuantumNewton1995 hq (n + m) L
      (Reflection.generators_satisfy _) hdiag hw hj (by omega)))
    (fun _ hj hjm => standardMatrixQuantumNewton1995 hq m M
      (Reflection.generators_satisfy _) hdiag hw' hj hjm) k hk

/-- Evaluate the two polynomial variables at the first two standard
characteristic minors in rank `n + 2`. -/
def firstTwoParameters (q : Kˣ) (n : ℕ) (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 2 → newtonWeight (q : K) k ≠ 0) :
    RankTwo.CenterParameters K →+* Subalgebra.center K
      (Reflection.Algebra (standardR (ι := Fin (n + 2)) (q : K))) :=
  let L := Reflection.generators (standardR (ι := Fin (n + 2)) (q : K))
  let σ := standardMinor1995 (q : K) (n + 1) (standardMatrixWord (q : K) (n + 1) L)
  let t : Subalgebra.center K _ :=
    ⟨σ 1, standardMinors1995_mem_center q.ne_zero (n + 1) hdiag hw (by omega)⟩
  let d : Subalgebra.center K _ :=
    ⟨σ 2, standardMinors1995_mem_center q.ne_zero (n + 1) hdiag hw (by omega)⟩
  Polynomial.eval₂RingHom ((Polynomial.aeval t : K[X] →ₐ[K] _).toRingHom) d

/-- The first two characteristic minors descend to the free rank-two
central generators with their specified normalizations. -/
theorem specializeCenter_firstTwoParameters (q : Kˣ) (n : ℕ) (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 2 → newtonWeight (q : K) k ≠ 0)
    (p : RankTwo.CenterParameters K) :
    specializeCenter (q : K) n 2 (firstTwoParameters q n hdiag hw p) = RankTwo.centerParameters q p := by
  let F := (specialize (q : K) n 2).toRingHom.comp
    ((Subalgebra.center K _).val.toRingHom.comp (firstTwoParameters q n hdiag hw))
  let G := RankTwo.centerParametersVal q
  have hw₂ : ∀ k, 0 < k → k ≤ 2 → newtonWeight (q : K) k ≠ 0 := fun k hk hk₂ => hw k hk (by omega)
  have eq₁ : F (Polynomial.C (Polynomial.X : K[X])) = G (Polynomial.C (Polynomial.X : K[X])) := by
    simp [F, G, firstTwoParameters, specialize_minor q.ne_zero n 1 hdiag hw (by decide : 1 ≤ 1 + 1),
      RankTwo.rankTwo_minor1995_one _ q.ne_zero _ (Reflection.generators_satisfy _) hdiag hw₂]
  have eq₂ : F Polynomial.X = G Polynomial.X := by
    simp [F, G, firstTwoParameters, specialize_minor q.ne_zero n 1 hdiag hw (by decide : 2 ≤ 1 + 1),
      RankTwo.rankTwo_minor1995_two _ q.ne_zero _ (Reflection.generators_satisfy _) hdiag hw₂]
  have hFG : F = G := by
    apply Polynomial.ringHom_ext
    · have hinner : F.comp Polynomial.C = G.comp Polynomial.C := by
        apply Polynomial.ringHom_ext
        · intro a
          change F (algebraMap K (RankTwo.CenterParameters K) a) =
            G (algebraMap K (RankTwo.CenterParameters K) a)
          rw [show G (algebraMap K (RankTwo.CenterParameters K) a) =
            algebraMap K _ a from RankTwo.centerParametersVal_algebraMap q a]
          simp [F, firstTwoParameters, Polynomial.algebraMap_apply]
        · exact eq₁
      exact fun a => DFunLike.congr_fun hinner a
    · exact eq₂
  apply Subtype.ext
  change F p = G p
  rw [hFG]

/-- The first two characteristic minors generate a polynomial algebra in
two variables in every rank at least two. -/
theorem firstTwoParameters_injective (q : Kˣ) (n : ℕ) (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 2 → newtonWeight (q : K) k ≠ 0) :
    Function.Injective (firstTwoParameters q n hdiag hw) := by
  intro p p' h
  apply RankTwo.centerParameters_injective q
  rw [← specializeCenter_firstTwoParameters q n hdiag hw p,
    ← specializeCenter_firstTwoParameters q n hdiag hw p', h]

/-- At a generic parameter the terminal-corner quotient maps the
arbitrary-rank center onto the entire rank-two center. -/
theorem specializeCenter_rankTwo_surjective (q : Kˣ) (n : ℕ)
    (horder : ∀ j : ℤ, j ≠ 0 → (q ^ 2) ^ j ≠ 1)
    (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 2 → newtonWeight (q : K) k ≠ 0) :
    Function.Surjective (specializeCenter (q : K) n 2) := by
  intro z
  obtain ⟨p, hp⟩ := (RankTwo.rankTwoCenterEquiv q horder).surjective z
  exact ⟨firstTwoParameters q n hdiag hw p, (specializeCenter_firstTwoParameters q n hdiag hw p).trans hp⟩

end

end QuantumCharacteristicIdentities.StandardCorner
