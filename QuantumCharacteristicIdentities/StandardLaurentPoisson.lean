module

public import QuantumCharacteristicIdentities.StandardLaurentFiber
public import QuantumCharacteristicIdentities.StandardPoissonCenterGeneration
public import QuantumCharacteristicIdentities.ClassicalReflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-! # Divided commutators at the classical fiber -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial Matrix

noncomputable section

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

local notation "ℒ" => K[T;T⁻¹]
local notation "𝒜" => StandardLaurentReflection K I
local notation "π" => (laurentParameterDifference (1 : Kˣ))

/-- The classical specialization as a map to the polynomial coordinate ring. -/
def standardLaurentToCoordinates : 𝒜 →+* MatrixCoordinates I K :=
  classicalCoordinateHom.toRingHom.comp (standardLaurentSpecialize (1 : Kˣ))

@[simp]
theorem standardLaurentToCoordinates_generator (a : I × I) :
    standardLaurentToCoordinates (Reflection.generators (standardLaurentBraid (K := K) (I := I)) a.1 a.2) =
      MvPolynomial.X a := by
  rcases a with ⟨i, j⟩
  change classicalCoordinateHom (standardLaurentSpecialize (1 : Kˣ) (Reflection.generators _ i j)) = _
  rw [standardLaurentSpecialize_generators]
  exact classicalCoordinateHom_generators i j

theorem standardLaurentToCoordinates_scalar (f : ℒ) :
    standardLaurentToCoordinates (algebraMap ℒ 𝒜 f) =
      MvPolynomial.C (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) f) := by
  show classicalCoordinateHom (standardLaurentSpecialize (1 : Kˣ) (algebraMap ℒ 𝒜 f)) = _
  rw [standardLaurentSpecialize_scalar]
  change classicalCoordinateHom (algebraMap K (Reflection.Algebra (standardR (ι := I) (1 : K))) _) = _
  rw [AlgHom.commutes]
  rfl

/-- Commutators in the Laurent reflection algebra are divisible by `T - 1`. -/
theorem laurentComm_divisible (x y : 𝒜) : ∃ z : 𝒜, π • z = x * y - y * x := by
  have hz : standardLaurentToCoordinates (x * y - y * x) = 0 := by
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  change classicalCoordinateHom (standardLaurentSpecialize (1 : Kˣ) (x * y - y * x)) = 0 at hz
  have hzero : standardLaurentSpecialize (1 : Kˣ) (x * y - y * x) = 0 := by
    apply (classicalReflectionEquiv (K := K) (I := I)).injective
    rw [map_zero]
    exact hz
  have hmem : x * y - y * x ∈ standardLaurentFiberIdeal (I := I) (1 : Kˣ) := by
    rw [← standardLaurentSpecialize_ker, RingHom.mem_ker]
    exact hzero
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨z, ?_⟩
  change algebraMap ℒ 𝒜 π * z = _
  rw [Algebra.commutes, hz]

private def laurentLinearDiagonal : Matrix (I × I) (I × I) ℒ :=
  Matrix.diagonal fun a => if a.1 = a.2 then 1 else
    if a.1 < a.2 then 1 + LaurentPolynomial.T (-1) else 0

omit [Fintype I] in
private theorem laurentBraid_split :
    (standardLaurentBraid (K := K) (I := I)) =
      (standardR (ι := I) (1 : K)).map LaurentPolynomial.C + π • laurentLinearDiagonal := by
  have hT : LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : ℒ) := by
    rw [← LaurentPolynomial.T_add]
    norm_num
  apply Matrix.ext
  intro a b
  simp only [standardLaurentBraid, standardR_one_apply, laurentLinearDiagonal, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst a
    by_cases hb : b.1 = b.2
    · have hs : b = b.swap := Prod.ext hb hb.symm
      have hlt : ¬ b.1 < b.2 := fun h => h.ne hb
      simp only [ite_eq_left hs, ite_eq_left hb, ite_eq_right hlt, ite_true, add_zero,
        map_one, mul_one, laurentParameterDifference, Units.val_one]
      abel
    · have hs : b ≠ b.swap := fun h => hb (congrArg Prod.fst h)
      by_cases hlt : b.1 < b.2
      · simp [hs, hb, hlt, laurentParameterDifference, sub_mul, mul_add, hT]
      · simp [hs, hb, hlt]
  · have hs : b.1 = b.2 → a ≠ b.swap := by
      intro hb h
      exact hab (h.trans (Prod.ext hb hb.symm).symm)
    by_cases hb : b.1 = b.2
    · simp [hab, hs hb]
    · simp [hab, hb, apply_ite]

omit [Fintype I] in
private theorem laurentLinearDiagonal_eval :
    (laurentLinearDiagonal (K := K) (I := I)).map (LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)) =
      Matrix.diagonal standardBraidLinearWeight := by
  apply Matrix.ext
  intro a b
  simp only [laurentLinearDiagonal, standardBraidLinearWeight, Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> norm_num

/-- The generator commutator divided by `T - 1` has the certified first-order tensor as its residue. -/
theorem standardLaurent_dividedGeneratorComm (a b : I × I) :
    let L := Reflection.generators (standardLaurentBraid (K := K) (I := I))
    ∃ z : 𝒜, π • z = L a.1 a.2 * L b.1 b.2 - L b.1 b.2 * L a.1 a.2 ∧
      standardLaurentToCoordinates z = reflectionBracket (MvPolynomial.X a) (MvPolynomial.X b) := by
  intro L
  let _ : Algebra K 𝒜 := Algebra.compHom 𝒜 LaurentPolynomial.C
  let X := Reflection.firstLeg L
  let P : Matrix (I × I) (I × I) 𝒜 := Reflection.scalarMatrix (standardR (ι := I) (1 : K))
  let D : Matrix (I × I) (I × I) 𝒜 :=
    Reflection.scalarMatrix (laurentLinearDiagonal (K := K) (I := I))
  let E := D * X * P * X + P * X * D * X - (X * D * X * P + X * P * X * D)
  let Q := D * X * D * X - X * D * X * D
  have hsplit : Reflection.scalarMatrix (A := 𝒜) (standardLaurentBraid (K := K) (I := I)) =
      P + π • D := by
    have he := congrArg (Reflection.scalarMatrix (A := 𝒜))
      (laurentBraid_split (K := K) (I := I))
    refine he.trans ?_
    apply Matrix.ext
    intro i j
    have hs : ((π • laurentLinearDiagonal : Matrix (I × I) (I × I) ℒ) i j) =
        π * laurentLinearDiagonal i j := rfl
    change algebraMap ℒ 𝒜 ((standardR (ι := I) (1 : K)).map LaurentPolynomial.C i j +
      (π • laurentLinearDiagonal : Matrix (I × I) (I × I) ℒ) i j) = P i j + (π • D) i j
    rw [hs, map_add, map_mul]
    rfl
  have hre : (P + π • D) * X * (P + π • D) * X = X * (P + π • D) * X * (P + π • D) := by
    have h := Reflection.generators_satisfy (standardLaurentBraid (K := K) (I := I))
    unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight at h
    rwa [hsplit] at h
  have hsum : X * P * X * P - P * X * P * X = π • (E + π • Q) := by
    dsimp only [E, Q]
    let δ := algebraMap ℒ (Matrix (I × I) (I × I) 𝒜) π
    have hδ (M : Matrix (I × I) (I × I) 𝒜) : π • M = δ * M := Algebra.smul_def π M
    have hmove (M N : Matrix (I × I) (I × I) 𝒜) : M * (δ * N) = δ * (M * N) := by
      rw [← mul_assoc, (Algebra.commutes π M).symm, mul_assoc]
    simp only [hδ, add_mul, mul_add, mul_sub, mul_assoc, hmove] at hre ⊢
    linear_combination (norm := abel) -hre
  let i := (a.1, b.1)
  let j := (a.2, b.2)
  refine ⟨(E + π • Q) i j, ?_, ?_⟩
  · have hP : P * X * P = Trace.liftSecond L := conjugate_firstLeg_standardR_one L
    have hv := congrArg (fun M : Matrix (I × I) (I × I) 𝒜 => M i j) hsum
    rw [mul_assoc X, mul_assoc X, hP] at hv
    change (Trace.liftFirst L * Trace.liftSecond L - Trace.liftSecond L * Trace.liftFirst L :
      Matrix (I × I) (I × I) 𝒜) i j = _ at hv
    rw [Matrix.sub_apply, ← RTT.pairMatrix_eq_liftFirst_mul_liftSecond,
      RTT.liftSecond_mul_liftFirst_apply] at hv
    exact hv.symm
  · let S := MatrixCoordinates I K
    let F := FractionRing S
    let e : S →+* F := algebraMap S F
    let f : 𝒜 →+* F := e.comp standardLaurentToCoordinates
    let W := (coordinateMatrix I K).map e
    apply IsFractionRing.injective S F
    have hfX : X.map f = Reflection.firstLeg W := by
      apply Matrix.ext
      intro s t
      simp only [X, W, Matrix.map_apply, Reflection.firstLeg]
      by_cases h : s.2 = t.2
      · rw [ite_eq_left h, ite_eq_left h]
        change e (standardLaurentToCoordinates (L s.1 t.1)) = _
        rw [standardLaurentToCoordinates_generator (s.1, t.1)]
        rfl
      · rw [ite_eq_right h, ite_eq_right h, map_zero]
    have hfP : P.map f = standardR (ι := I) (1 : F) := by
      apply Matrix.ext
      intro s t
      change e (standardLaurentToCoordinates (algebraMap ℒ 𝒜 (LaurentPolynomial.C (standardR (1 : K) s t)))) = _
      rw [standardLaurentToCoordinates_scalar, LaurentPolynomial.eval₂_C, RingHom.id_apply,
        standardR_one_apply, standardR_one_apply]
      split_ifs <;> simp
    have hfD : D.map f = Matrix.diagonal standardBraidLinearWeight := by
      apply Matrix.ext
      intro s t
      change e (standardLaurentToCoordinates (algebraMap ℒ 𝒜 (laurentLinearDiagonal s t))) = _
      rw [standardLaurentToCoordinates_scalar]
      have hs := congrArg (fun M : Matrix (I × I) (I × I) K => M s t)
        (laurentLinearDiagonal_eval (K := K) (I := I))
      rw [Matrix.map_apply] at hs
      rw [hs]
      simp only [Matrix.diagonal_apply, standardBraidLinearWeight]
      split_ifs <;> norm_num [e, show (MvPolynomial.C (2 : K) : S) = 2 from map_ofNat _ _]
      exact map_ofNat e 2
    have hfQ : (π • Q).map f = 0 := by
      apply Matrix.ext
      intro s t
      change f (algebraMap ℒ 𝒜 π * Q s t) = 0
      rw [map_mul]
      change e (standardLaurentToCoordinates (algebraMap ℒ 𝒜 π)) * _ = _
      rw [standardLaurentToCoordinates_scalar, laurentParameterDifference_eval, map_zero, map_zero, zero_mul]
    have hfE : E.map f = standardReflectionLinearTerm W := by
      change f.mapMatrix E = _
      dsimp only [E, standardReflectionLinearTerm]
      simp only [map_sub, map_add, map_mul, RingHom.mapMatrix_apply, hfX, hfP, hfD]
    change (f.mapMatrix (E + π • Q)) i j =
      e (reflectionBracket (MvPolynomial.X a) (MvPolynomial.X b))
    rw [map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hfE, hfQ, add_zero,
      reflectionBracket_X_X]
    rw [← Matrix.map_apply (f := e), reflectionPoissonMatrix_map, reflectionPoissonMatrix_eq_linearMatrix]
    rfl

private def dividedLaurentComm (x y : 𝒜) : 𝒜 :=
  (laurentComm_divisible x y).choose

private theorem smul_dividedLaurentComm (x y : 𝒜) :
    π • dividedLaurentComm x y = x * y - y * x :=
  (laurentComm_divisible x y).choose_spec

private theorem dividedLaurentComm_add (hπ : Function.Injective (fun z : 𝒜 => π • z))
    (x y z : 𝒜) : dividedLaurentComm (x + y) z = dividedLaurentComm x z + dividedLaurentComm y z := by
  apply hπ
  change π • _ = π • _
  rw [smul_dividedLaurentComm]
  change (x + y) * z - z * (x + y) = (algebraMap ℒ 𝒜 π) * (_ + _)
  conv_rhs => rw [mul_add]
  change _ = π • dividedLaurentComm x z + π • dividedLaurentComm y z
  simp only [smul_dividedLaurentComm, add_mul, mul_add]
  abel

private theorem dividedLaurentComm_mul (hπ : Function.Injective (fun z : 𝒜 => π • z))
    (x y z : 𝒜) :
    dividedLaurentComm (x * y) z = x * dividedLaurentComm y z + dividedLaurentComm x z * y := by
  apply hπ
  change π • _ = π • _
  calc
    _ = x * (y * z - z * y) + (x * z - z * x) * y := by
      rw [smul_dividedLaurentComm]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    _ = _ := by rw [← smul_dividedLaurentComm, ← smul_dividedLaurentComm,
      mul_smul_comm, smul_mul_assoc]
                change (algebraMap ℒ 𝒜 π) * _ + (algebraMap ℒ 𝒜 π) * _ =
                  (algebraMap ℒ 𝒜 π) * (_ + _)
                rw [mul_add]

/-- If `T - 1` acts injectively, a divided commutator with an arbitrary
element specializes to its Hamiltonian bracket with each coordinate. -/
theorem standardLaurentToCoordinates_dividedComm_generator
    (hπ : Function.Injective (fun z : 𝒜 => π • z))
    (x : 𝒜) (b : I × I) (z : 𝒜)
    (hz : π • z = x * Reflection.generators (standardLaurentBraid (K := K) (I := I)) b.1 b.2 -
      Reflection.generators (standardLaurentBraid (K := K) (I := I)) b.1 b.2 * x) :
    standardLaurentToCoordinates z = reflectionBracket (standardLaurentToCoordinates x) (MvPolynomial.X b) := by
  let g := Reflection.generators (standardLaurentBraid (K := K) (I := I)) b.1 b.2
  have hzg : z = dividedLaurentComm x g := hπ (hz.trans (smul_dividedLaurentComm x g).symm)
  rw [hzg]
  clear hzg hz z
  obtain ⟨r, hr⟩ : ∃ r, Reflection.quotientHom (standardLaurentBraid (K := K) (I := I)) r = x :=
    (Reflection.congruence (standardLaurentBraid (K := K) (I := I))).mkₐ_surjective x
  rw [← hr]
  clear hr x
  induction r using FreeAlgebra.induction with
  | grade0 k =>
    rw [AlgHom.commutes]
    have hd : dividedLaurentComm (algebraMap ℒ 𝒜 k) g = 0 := by
      apply hπ
      change π • _ = π • (0 : 𝒜)
      rw [smul_dividedLaurentComm, Algebra.commutes, sub_self]
      change 0 = algebraMap ℒ 𝒜 π * 0
      rw [mul_zero]
    rw [hd, map_zero, standardLaurentToCoordinates_scalar]
    simp [reflectionBracket_apply]
  | grade1 a =>
    change standardLaurentToCoordinates (dividedLaurentComm (Reflection.generators _ a.1 a.2) g) =
      reflectionBracket (standardLaurentToCoordinates (Reflection.generators _ a.1 a.2)) (MvPolynomial.X b)
    obtain ⟨y, hy, hres⟩ := standardLaurent_dividedGeneratorComm (K := K) a b
    have h : dividedLaurentComm (Reflection.generators _ a.1 a.2) g = y :=
      hπ ((smul_dividedLaurentComm _ _).trans hy.symm)
    rw [h, hres, standardLaurentToCoordinates_generator a]
  | add a b ha hb =>
    rw [map_add, dividedLaurentComm_add hπ, map_add, ha, hb, map_add]
    exact ((reflectionHamiltonian K _).map_add _ _).symm
  | mul a b ha hb =>
    rw [map_mul, dividedLaurentComm_mul hπ, map_add, map_mul, map_mul, ha, hb, map_mul,
      reflectionBracket_mul_left]
    ring

/-- Under `T - 1` cancellation, an actual central Laurent element specializes
into the center of the classical reflection bracket. -/
theorem standardLaurentToCoordinates_bracket_central
    (hπ : Function.Injective (fun z : 𝒜 => π • z)) (x : 𝒜)
    (hx : x ∈ Subalgebra.center ℒ 𝒜) (g : MatrixCoordinates I K) :
    reflectionBracket (standardLaurentToCoordinates x) g = 0 := by
  have hX (b : I × I) : reflectionBracket (standardLaurentToCoordinates x) (MvPolynomial.X b) = 0 := by
    rw [← standardLaurentToCoordinates_dividedComm_generator hπ x b 0, map_zero]
    change (algebraMap ℒ 𝒜 π) * 0 = _
    rw [mul_zero, Subalgebra.mem_center_iff.mp hx, sub_self]
  induction g using MvPolynomial.induction_on with
  | C k => simp [reflectionBracket_apply]
  | add a b ha hb =>
    rw [reflectionBracket_skew, reflectionBracket, map_add]
    change -(reflectionBracket a (standardLaurentToCoordinates x) +
      reflectionBracket b (standardLaurentToCoordinates x)) = 0
    simp only [reflectionBracket_skew a, reflectionBracket_skew b, ha, hb, neg_zero, zero_add]
  | mul_X a b ha => rw [reflectionBracket_mul_right, ha, hX, mul_zero, mul_zero, add_zero]

/-- Under cancellation by `T - 1`, the classical image of each central Laurent
element is a polynomial in the ordinary characteristic coefficients. -/
theorem standardLaurentToCoordinates_central_charpolyCoeffHom [CharZero K] (n : ℕ)
    (hπ : Function.Injective (fun z : StandardLaurentReflection K (Fin (n + 1)) => π • z))
    (x : StandardLaurentReflection K (Fin (n + 1)))
    (hx : x ∈ Subalgebra.center ℒ (StandardLaurentReflection K (Fin (n + 1)))) :
    ∃! p : MvPolynomial (Fin (n + 1)) K,
      charpolyCoeffHom K (n + 1) p = standardLaurentToCoordinates x :=
  (reflectionBracket_central_iff_existsUnique_charpolyCoeffHom n _).mp
    (standardLaurentToCoordinates_bracket_central hπ x hx)

end

end QuantumCharacteristicIdentities
