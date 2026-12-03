module

public import QuantumCharacteristicIdentities.StandardCenterModel
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Polynomial coefficients and ordered Laurent terms

The diagonal entry and both central parameters give a commutative coefficient
ring. The off-diagonal generators move across this ring by the forward and
inverse dilations.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RankTwo

open Polynomial Reflection
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- The universal reflection equation algebra with standard two-color braid. -/
abbrev UniversalRankTwo (q : Kˣ) := Reflection.Algebra (braid (q : K))

def genA (q : Kˣ) : UniversalRankTwo q := generators (braid (q : K)) 0 0
def genB (q : Kˣ) : UniversalRankTwo q := generators (braid (q : K)) 0 1
def genC (q : Kˣ) : UniversalRankTwo q := generators (braid (q : K)) 1 0
def genD (q : Kˣ) : UniversalRankTwo q := generators (braid (q : K)) 1 1

/-- Evaluate the diagonal variable together with the two central parameters. -/
def diagonalParameters (q : Kˣ) : (CenterParameters K)[X] →+* UniversalRankTwo q :=
  eval₂RingHom' (centerParametersVal q) (genA q) (fun p =>
    (show Commute (genA q) (centerParametersVal q p) from
      Subalgebra.mem_center_iff.mp (centerParameters q p).property (genA q)).symm)

@[simp] theorem diagonalParameters_X (q : Kˣ) : diagonalParameters q X = genA q := by
  simp [diagonalParameters]

@[simp] theorem diagonalParameters_C (q : Kˣ) (p : CenterParameters K) :
    diagonalParameters q (C p) = centerParametersVal q p := by simp [diagonalParameters]

@[simp] theorem diagonalParameters_algebraMap (q : Kˣ) (k : K) :
    diagonalParameters q (algebraMap K (CenterParameters K)[X] k) = algebraMap K (UniversalRankTwo q) k := by
  simp [Polynomial.algebraMap_apply, diagonalParameters, centerParametersVal, centerParameters]

private theorem semiconj_diagonalParameters (q : Kˣ) (r : CenterParameters K) (w : UniversalRankTwo q)
    (hX : SemiconjBy w (genA q) (centerParametersVal q r * genA q)) (p : (CenterParameters K)[X]) :
    SemiconjBy w (diagonalParameters q p) (diagonalParameters q (dilate r p)) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simpa only [map_add] using hp.add_right hp'
  | monomial n x =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, dilate_C, dilate_X,
      diagonalParameters_C, diagonalParameters_X]
    have hc : Commute w (centerParametersVal q x) :=
      Subalgebra.mem_center_iff.mp (centerParameters q x).property w
    exact SemiconjBy.mul_right hc (hX.pow_right n)

/-- Moving the raising entry past a coefficient applies the forward dilation. -/
theorem raising_mul_diagonalParameters (q : Kˣ) (p : (CenterParameters K)[X]) :
    genB q * diagonalParameters q p =
      diagonalParameters q (dilate (algebraMap K (CenterParameters K) ((q : K) ^ 2)) p) * genB q := by
  have hw := (weylRelations (q : K) q.ne_zero _ (generators_satisfy (braid (q : K)))).ba
  exact semiconj_diagonalParameters q _ _ (by
    change genB q * genA q = _
    rw [centerParametersVal_algebraMap, ← Algebra.smul_def, smul_mul_assoc]
    exact hw) p

/-- Moving the lowering entry past a coefficient applies the inverse dilation. -/
theorem lowering_mul_diagonalParameters (q : Kˣ) (p : (CenterParameters K)[X]) :
    genC q * diagonalParameters q p =
      diagonalParameters q (dilate (algebraMap K (CenterParameters K) (((q : K)⁻¹) ^ 2)) p) * genC q := by
  have hw := (weylRelations (q : K) q.ne_zero _ (generators_satisfy (braid (q : K)))).ac
  have hw' := congrArg ((((q : K)⁻¹) ^ 2) • · : UniversalRankTwo q → UniversalRankTwo q) hw
  simp only [smul_smul, ← mul_pow, inv_mul_cancel₀ q.ne_zero, one_pow, one_smul] at hw'
  exact semiconj_diagonalParameters q _ _ (by
    change genC q * genA q = _
    rw [centerParametersVal_algebraMap, ← Algebra.smul_def, smul_mul_assoc]
    exact hw'.symm) p

/-- The coefficient for lowering followed by raising. -/
def lowerRaiseCoefficient (q : Kˣ) : (CenterParameters K)[X] := laurentQuadratic q (C (X : K[X])) X

/-- The coefficient for raising followed by lowering. -/
def raiseLowerCoefficient (_q : Kˣ) : (CenterParameters K)[X] := X * (C (C (X : K[X])) - X) - C X

@[simp] theorem diagonalParameters_lowerRaise (q : Kˣ) :
    diagonalParameters q (lowerRaiseCoefficient q) = genC q * genB q := by
  have h := (weylRelations (q : K) q.ne_zero _ (generators_satisfy (braid (q : K)))).cb
  unfold lowerRaiseCoefficient laurentQuadratic
  simp only [map_sub (diagonalParameters q), map_mul (diagonalParameters q),
    diagonalParameters_C, diagonalParameters_X, centerParametersVal_algebraMap,
    centerParametersVal_trace, centerParametersVal_det, ← Algebra.smul_def, smul_mul_assoc]
  exact h.symm

@[simp] theorem diagonalParameters_raiseLower (q : Kˣ) :
    diagonalParameters q (raiseLowerCoefficient q) = genB q * genC q := by
  have h := (weylRelations (q : K) q.ne_zero _ (generators_satisfy (braid (q : K)))).bc
  unfold raiseLowerCoefficient
  simp only [map_sub (diagonalParameters q), map_mul (diagonalParameters q),
    diagonalParameters_X, diagonalParameters_C, centerParametersVal_trace, centerParametersVal_det]
  exact h.symm

/-- The ordered monomials have either a raising power or a strictly
positive lowering power, with the latter indexed from degree `-1`. -/
def orderedTerm (q : Kˣ) : ℕ ⊕ ℕ → UniversalRankTwo q
  | .inl k => genB q ^ k
  | .inr k => genC q ^ (k + 1)

/-- Every element is a finite sum of ordered Laurent terms with polynomial
coefficients in the diagonal entry, trace and determinant. -/
theorem orderedTerm_spans (q : Kˣ) (x : UniversalRankTwo q) :
    ∃ coefficients : (ℕ ⊕ ℕ) →₀ (CenterParameters K)[X],
      (coefficients.sum fun i c => diagonalParameters q c * orderedTerm q i) = x := by
  let A := UniversalRankTwo q
  let D := (CenterParameters K)[X]
  let _ : Module D A := Module.compHom A (diagonalParameters q)
  let S : Submodule D A := Submodule.span D (Set.range (orderedTerm q))
  have hterm (i : ℕ ⊕ ℕ) : orderedTerm q i ∈ S := Submodule.subset_span ⟨i, rfl⟩
  have hB (k : ℕ) : genB q ^ k ∈ S := hterm (.inl k)
  have hC (k : ℕ) : genC q ^ k ∈ S := by
    cases k with
    | zero => simpa only [pow_zero] using hB 0
    | succ k => exact hterm (.inr k)
  have hsmul (p : D) (y : A) (hy : y ∈ S) : diagonalParameters q p * y ∈ S := S.smul_mem p hy
  have hstable (w : A) (dilation : D → D)
      (hmove : ∀ p : D, w * diagonalParameters q p = diagonalParameters q (dilation p) * w)
      (hbase : ∀ i, w * orderedTerm q i ∈ S) {y : A} (hy : y ∈ S) : w * y ∈ S := by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hbase i
    | zero => rw [mul_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
    | smul p a _ ha =>
      change w * (diagonalParameters q p * a) ∈ S
      rw [← mul_assoc, hmove, mul_assoc]
      exact hsmul _ _ ha
  have hraise (y : A) (hy : y ∈ S) : genB q * y ∈ S := by
    apply hstable (genB q) _ (raising_mul_diagonalParameters q) _ hy
    intro i
    cases i with
    | inl k => exact (pow_succ' (genB q) k ▸ hB (k + 1))
    | inr k =>
      change genB q * genC q ^ (k + 1) ∈ S
      rw [pow_succ', ← mul_assoc, ← diagonalParameters_raiseLower]
      exact hsmul _ _ (hC k)
  have hlower (y : A) (hy : y ∈ S) : genC q * y ∈ S := by
    apply hstable (genC q) _ (lowering_mul_diagonalParameters q) _ hy
    intro i
    cases i with
    | inr k => exact (pow_succ' (genC q) (k + 1) ▸ hC (k + 1 + 1))
    | inl k =>
      cases k with
      | zero => simpa only [orderedTerm, pow_zero, mul_one, pow_one] using hC 1
      | succ k =>
        change genC q * genB q ^ (k + 1) ∈ S
        rw [pow_succ', ← mul_assoc, ← diagonalParameters_lowerRaise]
        exact hsmul _ _ (hB k)
  have hA (y : A) (hy : y ∈ S) : genA q * y ∈ S := by
    rw [← diagonalParameters_X]
    exact hsmul _ _ hy
  have hd : diagonalParameters q (C (C (X : K[X])) -
      algebraMap K D (((q : K)⁻¹) ^ 2) * X) = genD q := by
    rw [map_sub (diagonalParameters q), map_mul (diagonalParameters q), diagonalParameters_C,
      diagonalParameters_X, diagonalParameters_algebraMap, centerParametersVal_trace, ← Algebra.smul_def]
    change ((q : K)⁻¹) ^ 2 • genA q + genD q - ((q : K)⁻¹) ^ 2 • genA q = genD q
    abel
  have hD (y : A) (hy : y ∈ S) : genD q * y ∈ S := by
    rw [← hd]
    exact hsmul _ _ hy
  have hgen (i j : Fin 2) (y : A) (hy : y ∈ S) :
      generators (braid (q : K)) i j * y ∈ S := by
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact hA y hy
    · exact hraise y hy
    · exact hlower y hy
    · exact hD y hy
  have hleft (a : A) (y : A) (hy : y ∈ S) : a * y ∈ S := by
    obtain ⟨a', rfl⟩ : ∃ a', Reflection.quotientHom (braid (q : K)) a' = a :=
      (Reflection.congruence (braid (q : K))).mkₐ_surjective a
    induction a' using FreeAlgebra.induction generalizing y with
    | grade0 k =>
      rw [AlgHom.commutes, ← diagonalParameters_algebraMap q k]
      exact hsmul _ _ hy
    | grade1 i => exact hgen i.1 i.2 y hy
    | mul a b ha hb => rw [map_mul, mul_assoc]; exact ha _ (hb _ hy)
    | add a b ha hb => rw [map_add, add_mul]; exact S.add_mem (ha _ hy) (hb _ hy)
  have hone : (1 : A) ∈ S := by simpa only [pow_zero] using hB 0
  have hx : x ∈ S := by simpa only [mul_one] using hleft x 1 hone
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp hx

@[simp] theorem freeLaurentRepresentation_diagonalParameters (q : Kˣ) (p : (CenterParameters K)[X]) :
    freeLaurentRepresentation q (diagonalParameters q p) = dilatedTerm (laurentQ q) 0 p := by
  have h : (freeLaurentRepresentation q).toRingHom.comp (diagonalParameters q) =
      dilatedTermConstant (laurentQ q) := by
    apply Polynomial.ringHom_ext
    · intro x
      change freeLaurentRepresentation q (diagonalParameters q (C x)) = dilatedTerm (laurentQ q) 0 (C x)
      rw [diagonalParameters_C, freeLaurentRepresentation_parameters]
    · change freeLaurentRepresentation q (diagonalParameters q X) = dilatedTerm (laurentQ q) 0 X
      rw [diagonalParameters_X]
      exact laurentRepresentation_entry q _ _ 0 0
  exact DFunLike.congr_fun h p

/-- The signed Laurent degree of an ordered monomial. -/
def orderedIndex : ℕ ⊕ ℕ → ℤ
  | .inl k => k
  | .inr k => -(k + 1 : ℤ)

private theorem orderedIndex_injective : Function.Injective orderedIndex := by
  intro i j h
  cases i <;> cases j <;> simp only [orderedIndex] at h <;> try omega
  · congr 1
    omega
  · congr 1
    omega

private def loweringPowerCoefficient (q : Kˣ) : ℕ → (CenterParameters K)[X]
  | 0 => 1
  | k + 1 => loweringPowerCoefficient q k *
      dilate (((laurentQ (B := CenterParameters K) q) ^ (-(k : ℤ)) : (CenterParameters K)ˣ).val)
        (lowerRaiseCoefficient q)

private theorem lowerRaiseCoefficient_ne_zero (q : Kˣ) : lowerRaiseCoefficient q ≠ 0 := by
  intro he
  have h0 : (lowerRaiseCoefficient q).coeff 0 = -(X : CenterParameters K) := by
    simp only [lowerRaiseCoefficient, laurentQuadratic, coeff_sub, mul_coeff_zero, coeff_X_zero,
      coeff_C_zero, mul_zero, zero_mul, zero_sub]
  rw [he, coeff_zero] at h0
  exact neg_ne_zero.mpr X_ne_zero h0.symm

private theorem dilate_ne_zero {B : Type*} [CommRing B] (u : Bˣ) {p : B[X]} (hp : p ≠ 0) :
    dilate (u : B) p ≠ 0 := by
  intro he
  have h := congrArg (dilate ((u⁻¹ : Bˣ) : B)) he
  rw [dilate_dilate, ← Units.val_mul, inv_mul_cancel, Units.val_one, dilate_one, map_zero] at h
  exact hp h

private theorem loweringPowerCoefficient_ne_zero (q : Kˣ) (k : ℕ) : loweringPowerCoefficient q k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih => exact mul_ne_zero ih (dilate_ne_zero _ (lowerRaiseCoefficient_ne_zero q))

private def orderedCoefficient (q : Kˣ) : ℕ ⊕ ℕ → (CenterParameters K)[X]
  | .inl _ => 1
  | .inr k => loweringPowerCoefficient q (k + 1)

private theorem orderedCoefficient_ne_zero (q : Kˣ) (i : ℕ ⊕ ℕ) : orderedCoefficient q i ≠ 0 := by
  cases i with
  | inl _ => exact one_ne_zero
  | inr k => exact loweringPowerCoefficient_ne_zero q (k + 1)

private theorem freeLaurentRepresentation_orderedTerm (q : Kˣ) (i : ℕ ⊕ ℕ) :
    freeLaurentRepresentation q (orderedTerm q i) =
      dilatedTerm (laurentQ q) (orderedIndex i) (orderedCoefficient q i) := by
  let r := laurentQ (B := CenterParameters K) q
  have hB : freeLaurentRepresentation q (genB q) = dilatedTerm r 1 1 :=
    laurentRepresentation_entry q _ _ 0 1
  have hC : freeLaurentRepresentation q (genC q) = dilatedTerm r (-1) (lowerRaiseCoefficient q) :=
    laurentRepresentation_entry q _ _ 1 0
  have hpowB (k : ℕ) : (dilatedTerm r 1 1) ^ k = dilatedTerm r k 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih, dilatedTerm_mul, map_one, mul_one, Nat.cast_succ]
  have hpowC (k : ℕ) : (dilatedTerm r (-1) (lowerRaiseCoefficient q)) ^ k =
      dilatedTerm r (-(k : ℤ)) (loweringPowerCoefficient q k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ih, dilatedTerm_mul, loweringPowerCoefficient, Nat.cast_succ,
        neg_add_rev, add_comm (-1 : ℤ)]
  cases i with
  | inl k => rw [orderedTerm, map_pow, hB, hpowB]; rfl
  | inr k => rw [orderedTerm, map_pow, hC, hpowC]; rfl

/-- A finite normal form has unique coefficients, by reading off the
Laurent degrees in the model and cancelling the nonzero lowering factors. -/
theorem freeLaurentRepresentation_injective (q : Kˣ) : Function.Injective (freeLaurentRepresentation q) := by
  classical
  intro x y hxy
  have hz : freeLaurentRepresentation q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨a, ha⟩ := orderedTerm_spans q (x - y)
  rw [← ha, Finsupp.sum, map_sum] at hz
  have hterm (i : ℕ ⊕ ℕ) :
      freeLaurentRepresentation q (diagonalParameters q (a i) * orderedTerm q i) =
        dilatedTerm (laurentQ q) (orderedIndex i) (a i * orderedCoefficient q i) := by
    rw [map_mul, freeLaurentRepresentation_diagonalParameters, freeLaurentRepresentation_orderedTerm,
      dilatedTerm_mul, zero_add, zpow_zero, Units.val_one, dilate_one]
  simp only [hterm] at hz
  have ha0 : a = 0 := by
    apply Finsupp.ext
    intro i
    rw [Finsupp.zero_apply]
    by_contra hi
    have his : i ∈ a.support := Finsupp.mem_support_iff.mpr hi
    let r := laurentQ (B := CenterParameters K) q
    let read : DilatedLaurent r →+ DilatedCoefficients r :=
      (Finsupp.lapply (R := DilatedCoefficients r) (Multiplicative.ofAdd (orderedIndex i))).toAddMonoidHom.comp
        SkewMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    have he := congrArg read hz
    rw [map_sum, map_zero] at he
    have readTerm (j : ℕ ⊕ ℕ) : read (dilatedTerm r (orderedIndex j) (a j * orderedCoefficient q j)) =
        if j = i then (a j * orderedCoefficient q j : DilatedCoefficients r) else 0 := by
      change (SkewMonoidAlgebra.single (Multiplicative.ofAdd (orderedIndex j))
        (a j * orderedCoefficient q j : DilatedCoefficients r)).coeff (Multiplicative.ofAdd (orderedIndex i)) = _
      rw [SkewMonoidAlgebra.coeff_single_apply]
      exact if_congr (show Multiplicative.ofAdd (orderedIndex j) = Multiplicative.ofAdd (orderedIndex i) ↔ j = i
        from orderedIndex_injective.eq_iff) rfl rfl
    change (∑ j ∈ a.support, read (dilatedTerm r (orderedIndex j) (a j * orderedCoefficient q j))) = 0 at he
    simp only [readTerm] at he
    change (∑ j ∈ a.support, if j = i then a j * orderedCoefficient q j else (0 : (CenterParameters K)[X])) = 0 at he
    rw [Finset.sum_eq_single_of_mem i his (fun j _ hj => ite_eq_right hj), ite_eq_left rfl] at he
    exact hi ((mul_eq_zero.mp (show a i * orderedCoefficient q i = 0 from he)).resolve_right
      (orderedCoefficient_ne_zero q i))
  rw [ha0, Finsupp.sum_zero_index] at ha
  exact sub_eq_zero.mp ha.symm

/-- For a parameter of infinite multiplicative order, the universal rank-two
reflection equation algebra has polynomial center freely generated by its
normalized trace and determinant. -/
noncomputable def rankTwoCenterEquiv (q : Kˣ)
    (hq : ∀ j : ℤ, j ≠ 0 → (q ^ 2) ^ j ≠ 1) :
    CenterParameters K ≃+* Subalgebra.center K (UniversalRankTwo q) :=
  RingEquiv.ofBijective (centerParameters q) ⟨centerParameters_injective q,
    centerParameters_surjective_of_faithful q hq (freeLaurentRepresentation_injective q)⟩

end

end QuantumCharacteristicIdentities.RankTwo
