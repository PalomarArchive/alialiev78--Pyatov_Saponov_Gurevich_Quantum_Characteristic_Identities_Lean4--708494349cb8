module

public import QuantumCharacteristicIdentities.StandardCharacteristic

/-!
# The determinant-one standard reflection equation algebra

In the remark following (2.13) of Pyatov–Saponov (1995), the determinant
is `q^(1−N) σ_q(N)`. The special-linear specialization imposes that
this element is equal to one in the standard reflection equation algebra.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix BraidWord
open scoped BigOperators

variable {K A B : Type*} [Field K] [Ring A] [_root_.Algebra K A] [Ring B] [_root_.Algebra K B]

private theorem matrixContraction_map_hom {D : Type*} [Fintype D] (f : A →ₐ[K] B)
    (u v : D → K) (X : Matrix D D A) :
    f (matrixContraction u v X) = matrixContraction u v (X.map f) := by
  change f ((Trace.scalarRow v * X * Trace.scalarColumn u : Matrix Unit Unit A) () ()) = _
  have hrow : (Trace.scalarRow v : Matrix Unit D A).map f = (Trace.scalarRow v : Matrix Unit D B) := by
    ext a b
    simp [Trace.scalarRow]
  have hcol : (Trace.scalarColumn u : Matrix D Unit A).map f = (Trace.scalarColumn u : Matrix D Unit B) := by
    ext a b
    simp [Trace.scalarColumn]
  change ((Trace.scalarRow v * X * Trace.scalarColumn u : Matrix Unit Unit A).map f) () () = _
  rw [Matrix.map_mul (f := f), Matrix.map_mul (f := f), hrow, hcol]
  rfl

/-- The concrete standard minors are preserved by a homomorphism of coefficient algebras. -/
theorem standardMinor1995_map_hom (q : K) (n : ℕ) (L : Matrix (Fin (n+1)) (Fin (n+1)) A)
    (f : A →ₐ[K] B) (j : ℕ) :
    f (standardMinor1995 q n (standardMatrixWord q n L) j) =
      standardMinor1995 q n (standardMatrixWord q n (L.map f)) j := by
  have hw (a j : ℕ) : f.mapMatrix (ascending (standardMatrixWord q n L) a j) =
      ascending (standardMatrixWord q n (L.map f)) a j := by
    induction j generalizing a with
    | zero => simp [ascending]
    | succ j ih =>
      rw [ascending, ascending, map_mul, ih, AlgHom.mapMatrix_apply, standardMatrixWord_map]
  by_cases hj : j = 0
  · simp [standardMinor1995, hj]
  · simp only [standardMinor1995, hj, ite_false, map_smul, matrixContraction_map_hom]
    congr 1
    change matrixContraction _ _ (f.mapMatrix _) = _
    rw [map_pow, hw]

/-- The determinant of the standard `L`-matrix in the 1995 normalization. -/
noncomputable def standardDeterminant1995 (q : K) (n : ℕ)
    (L : Matrix (Fin (n+1)) (Fin (n+1)) A) : A :=
  algebraMap K A (q ^ (1 - ((n+1 : ℕ) : ℤ))) *
    standardMinor1995 q n (standardMatrixWord q n L) (n+1)

theorem standardDeterminant1995_map_hom (q : K) (n : ℕ)
    (L : Matrix (Fin (n+1)) (Fin (n+1)) A) (f : A →ₐ[K] B) :
    f (standardDeterminant1995 q n L) = standardDeterminant1995 q n (L.map f) := by
  rw [standardDeterminant1995, standardDeterminant1995, map_mul, AlgHom.commutes, standardMinor1995_map_hom]

/-- A normalized standard minor commutes with each entry of a standard
reflection-equation matrix in any coefficient algebra. -/
theorem standardMinor1995_commutes_entry {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n+1)) (Fin (n+1)) A) (hre : Reflection.Satisfies (standardR q) L)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ i, 0 < i → i ≤ n+1 → newtonWeight q i ≠ 0)
    {j : ℕ} (hj : j ≤ n+1) (a b : Fin (n+1)) :
    Commute (L a b) (standardMinor1995 q n (standardMatrixWord q n L) j) := by
  let R := standardR (ι := Fin (n+1)) q
  let G := Reflection.generators R
  let f := Reflection.lift R L hre
  have he := Subalgebra.mem_center_iff.mp (standardMinors1995_mem_center hq n hdiag hw hj) (G a b)
  have hg : G.map f = L := Matrix.ext (Reflection.lift_generators R L hre)
  have h : f (G a b) = L a b := Reflection.lift_generators R L hre a b
  change G a b * standardMinor1995 q n (standardMatrixWord q n G) j =
    standardMinor1995 q n (standardMatrixWord q n G) j * G a b at he
  show L a b * _ = _ * L a b
  simpa only [map_mul, standardMinor1995_map_hom, hg, h] using congrArg f he

/-- The characteristic equation makes the standard matrix invertible
whenever its normalized determinant is inverted. -/
theorem standardMatrix_isUnit_of_det_isUnit {q : K} (hq : q ≠ 0) (n : ℕ)
    (L : Matrix (Fin (n+1)) (Fin (n+1)) A) (hre : Reflection.Satisfies (standardR q) L)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ i, 0 < i → i ≤ n+1 → newtonWeight q i ≠ 0)
    (hdet : IsUnit (standardDeterminant1995 q n L)) : IsUnit L := by
  let σ := standardMinor1995 q n (standardMatrixWord q n L)
  let c (j : ℕ) := Matrix.scalar (Fin (n+1)) (σ j)
  have hσ : IsUnit (σ (n+1)) := ((Algebra.commute_algebraMap_left _ _).isUnit_mul_iff.mp hdet).2
  have hC : IsUnit (c (n+1)) := hσ.map (Matrix.scalar (Fin (n+1)))
  let Y := ∑ i ∈ Finset.range (n+1), (-L) ^ i * c (n+1-(i+1))
  have hprod : (-L) * Y = -c (n+1) := by
    have hCH : (∑ i ∈ Finset.range (n+2), (-L) ^ i * c (n+1-i)) = 0 :=
      standardCayleyHamilton1995 hq n L hre hdiag hw
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero] at hCH
    apply eq_neg_of_add_eq_zero_left
    change (-L) * (∑ i ∈ Finset.range (n+1), (-L) ^ i * c (n+1-(i+1))) + c (n+1) = 0
    simpa only [Finset.mul_sum, ← mul_assoc, ← pow_succ'] using hCH
  have hcomm : Commute (-L) Y := by
    apply Commute.sum_right
    intro i _
    apply ((Commute.refl (-L)).pow_right i).mul_right
    apply Commute.neg_left
    show L * c _ = c _ * L
    ext a b
    simp only [c, Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact (standardMinor1995_commutes_entry hq n L hre hdiag hw (Nat.sub_le _ _) a b).eq
  have hunit : IsUnit ((-L) * Y) := hprod.symm ▸ hC.neg
  simpa only [neg_neg] using (hcomm.isUnit_mul_iff.mp hunit).1.neg

private theorem reflection_firstLeg_scalar (t : K) (n : ℕ) :
    Reflection.firstLeg (Matrix.scalar (Fin (n+1)) t) =
      t • (1 : Matrix (Fin (n+1) × Fin (n+1)) (Fin (n+1) × Fin (n+1)) K) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : i = j <;> simp [Reflection.firstLeg, Matrix.diagonal_apply, Matrix.one_apply,
    Prod.mk.injEq, h, mul_ite]

theorem standardScalar_satisfies (q t : K) (n : ℕ) :
    Reflection.Satisfies (standardR q) (Matrix.scalar (Fin (n+1)) t) := by
  rw [Reflection.Satisfies, Reflection.relationLeft, Reflection.relationRight, reflection_firstLeg_scalar]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]

/-- The determinant of a scalar standard reflection-equation matrix. -/
theorem standardDeterminant1995_scalar {q : K} (hq : q ≠ 0) (n : ℕ) (t : K)
    (hdiag : q + q⁻¹ ≠ 0) (hw : ∀ i, 0 < i → i ≤ n+1 → newtonWeight q i ≠ 0) :
    standardDeterminant1995 q n (Matrix.scalar (Fin (n+1)) t) =
      (q ^ n)⁻¹ * (t * (-q⁻¹)^n) ^ (n+1) := by
  let L := Matrix.scalar (Fin (n+1)) t
  let r := standardMatrixWord q n L
  let u := standardTopColumn q n
  let v := standardTopCovector q n
  let U : Matrix (StandardTensor n) Unit K := Trace.scalarColumn u
  let V : Matrix Unit (StandardTensor n) K := Trace.scalarRow v
  let P := U * V
  let s := standardMatrixSystem q hq n L
  have hn (i : ℕ) (hi : i < n+1) : qInteger q (i+1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hq) (hw _ (by omega) hi)
  have hVU : V * U = 1 := Trace.scalar_row_column_eq_one u v
    (standardTop_pairing q n (tensorEpsilonSquaredNorm_ne_zero q hq _ hn))
  have hPU : P * U = U := by simp only [P, Matrix.mul_assoc, hVU, Matrix.mul_one]
  have hP : P = Hecke.antisymmetrizer s.T (q ^ 2) (n+1) :=
    standardMatrixWord_top_eq q hq n L hdiag hn
  have hR (i : ℕ) (hi : i+1 < n+1) : r (i+1) * U = (-q⁻¹ : K) • U := by
    have h := s.left_eigen (n := n+1) le_rfl hi
    change (standardMatrixSystem q hq n L).T i * _ = _ at h
    rw [← hP, standardMatrixSystem_T, Matrix.smul_mul] at h
    have he : r (i+1) * P = (-q⁻¹ : K) • P := by
      calc
        _ = (-q)⁻¹ • ((-q) • (r (i+1) * P)) := by
          rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hq), one_smul]
        _ = _ := by rw [h, inv_neg]
    rw [← hPU, ← Matrix.mul_assoc, he, Matrix.smul_mul, hPU]
  have htail (i j : ℕ) (hi : 0 < i) (hij : i+j ≤ n+1) :
      ascending r i j * U = (-q⁻¹ : K) ^ j • U := by
    induction j generalizing i with
    | zero => simp [ascending]
    | succ j ih =>
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [ascending, Matrix.mul_assoc, ih (i+1+1) (by omega) (by omega), Matrix.mul_smul,
        hR i (by omega), smul_smul, pow_succ]
  have h0 : r 0 = t • (1 : Matrix (StandardTensor n) (StandardTensor n) K) := by
    change Trace.liftFirst L = _
    ext ⟨a,w⟩ ⟨b,v⟩
    by_cases h : w = v <;> simp [Trace.liftFirst, L, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq, h, mul_ite]
  let W := ascending r 0 (n+1)
  have hW : W * U = (t * (-q⁻¹)^n) • U := by
    change (r 0 * ascending r 1 n) * U = _
    rw [Matrix.mul_assoc, h0, htail 1 n (by omega) (by omega), Matrix.smul_mul,
      Matrix.one_mul, smul_smul]
  have hpow (j : ℕ) : W ^ j * U = (t * (-q⁻¹)^n)^j • U := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hW, smul_smul, pow_succ]
  have hminor : minorNormalization q (n+1) (n+1) = 1 := by
    have hzero : weightFactorial q 0 = 1 := by simp [weightFactorial]
    rw [minorNormalization, Nat.sub_self, hzero, mul_one,
      div_self (weightFactorial_ne_zero q hw le_rfl)]
  have he : (1 : ℤ) - ((n+1 : ℕ) : ℤ) = -(n : ℤ) := by omega
  rw [standardDeterminant1995, standardMinor1995_eq, matrixMinor,
    ite_eq_right (Nat.succ_ne_zero _), hminor, one_smul, he, zpow_neg, zpow_natCast,
    Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  change (V * W ^ (n+1) * U) () () = _
  rw [Matrix.mul_assoc, hpow, Matrix.mul_smul, hVU, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

namespace SpecialLinear

abbrev braiding (q : K) (n : ℕ) := standardR (ι := Fin (n+1)) q

/-- The two-sided congruence generated by the equation `Det L = 1`. -/
def congruence (q : K) (n : ℕ) : RingCon (Reflection.Algebra (braiding q n)) :=
  ringConGen fun a b => a = standardDeterminant1995 q n (Reflection.generators (braiding q n)) ∧ b = 1

/-- The standard determinant-one reflection equation algebra. -/
def Algebra (q : K) (n : ℕ) := (congruence q n).Quotient

instance (q : K) (n : ℕ) : Ring (Algebra q n) :=
  inferInstanceAs (Ring (congruence q n).Quotient)

instance (q : K) (n : ℕ) : _root_.Algebra K (Algebra q n) :=
  inferInstanceAs (_root_.Algebra K (congruence q n).Quotient)

/-- Quotient map from the universal standard reflection equation algebra. -/
def quotientHom (q : K) (n : ℕ) : Reflection.Algebra (braiding q n) →ₐ[K] Algebra q n :=
  (congruence q n).mkₐ K

/-- The matrix of generating elements in the determinant-one quotient. -/
def generators (q : K) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) (Algebra q n) :=
  (Reflection.generators (braiding q n)).map (quotientHom q n)

theorem generators_satisfy (q : K) (n : ℕ) : Reflection.Satisfies (braiding q n) (generators q n) := by
  unfold generators
  exact (Reflection.generators_satisfy (braiding q n)).map (quotientHom q n)

@[simp] theorem determinant_generators (q : K) (n : ℕ) :
    standardDeterminant1995 q n (generators q n) = 1 := by
  rw [generators, ← standardDeterminant1995_map_hom]
  exact Quotient.sound (RingConGen.Rel.of _ _ ⟨rfl, rfl⟩)


/-- A standard reflection-equation solution with determinant one factors
through the determinant-one quotient. -/
noncomputable def lift (q : K) (n : ℕ) (L : Matrix (Fin (n+1)) (Fin (n+1)) A)
    (hL : Reflection.Satisfies (braiding q n) L) (hDet : standardDeterminant1995 q n L = 1) :
    Algebra q n →ₐ[K] A :=
  (congruence q n).liftₐ (Reflection.lift _ L hL) <| by
    rw [congruence, RingCon.ringConGen_le]
    intro a b hab
    obtain ⟨rfl, rfl⟩ := hab
    rw [RingCon.ker_apply]
    let f := Reflection.lift (braiding q n) L hL
    change f (standardDeterminant1995 q n (Reflection.generators (braiding q n))) = f 1
    have h : (Reflection.generators (braiding q n)).map f = L :=
      Matrix.ext (Reflection.lift_generators (braiding q n) L hL)
    rw [standardDeterminant1995_map_hom q n _ f, h, hDet, map_one]

@[simp] theorem lift_generators (q : K) (n : ℕ) (L : Matrix (Fin (n+1)) (Fin (n+1)) A)
    (hL : Reflection.Satisfies (braiding q n) L) (hDet : standardDeterminant1995 q n L = 1)
    (i j : Fin (n+1)) : lift q n L hL hDet (generators q n i j) = L i j :=
  (RingCon.liftₐ_mk _ _ _ _).trans (Reflection.lift_generators _ _ _ _ _)

theorem hom_ext (q : K) (n : ℕ) {f g : Algebra q n →ₐ[K] A}
    (h : ∀ i j, f (generators q n i j) = g (generators q n i j)) : f = g := by
  apply RingCon.Quotient.hom_extₐ
  exact Reflection.hom_ext _ h

/-- The quotient represents standard reflection-equation solutions of determinant one. -/
noncomputable def representationEquiv (q : K) (n : ℕ) :
    (Algebra q n →ₐ[K] A) ≃
      {L : Matrix (Fin (n+1)) (Fin (n+1)) A //
        Reflection.Satisfies (braiding q n) L ∧ standardDeterminant1995 q n L = 1} where
  toFun f := ⟨(generators q n).map f, (generators_satisfy q n).map f,
    (standardDeterminant1995_map_hom q n (generators q n) f).symm.trans
      ((congrArg f (determinant_generators q n)).trans (map_one f))⟩
  invFun L := lift q n L.1 L.2.1 L.2.2
  left_inv _ := hom_ext q n fun i j => lift_generators _ _ _ _ _ i j
  right_inv L := Subtype.ext (Matrix.ext (lift_generators q n L.1 L.2.1 L.2.2))

/-- In the quotient the highest minor equals the scalar `q^(N-1)`. -/
theorem top_minor_generators (q : K) (hq : q ≠ 0) (n : ℕ) :
    standardMinor1995 q n (standardMatrixWord q n (generators q n)) (n+1) =
      algebraMap K (Algebra q n) (q ^ n) := by
  have h := determinant_generators q n
  change algebraMap K (Algebra q n) (q ^ (1 - ((n+1 : ℕ) : ℤ))) *
    standardMinor1995 q n (standardMatrixWord q n (generators q n)) (n+1) = 1 at h
  have he : (1 : ℤ) - ((n+1 : ℕ) : ℤ) = -(n : ℤ) := by omega
  rw [he, zpow_neg, zpow_natCast] at h
  have h' := congrArg (fun a => algebraMap K (Algebra q n) (q ^ n) * a) h
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hq), map_one, one_mul, mul_one] at h'
  exact h'

/-- Equation (2.11) in the actual determinant-one quotient. -/
theorem quantumNewton1995 {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0) {i : ℕ} (hi : 0 < i) (hin : i ≤ n+1) :
    QuantumNewton q (standardPowerSum1995 q (generators q n))
      (standardMinor1995 q n (standardMatrixWord q n (generators q n))) i :=
  standardMatrixQuantumNewton1995 hq n (generators q n) (generators_satisfy q n) hdiag hw hi hin

/-- Equation (2.17) in the actual determinant-one quotient. -/
theorem cayleyHamilton1995 {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0) :
    let L := generators q n
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∑ i ∈ Finset.range (n+2), (-L) ^ i * Matrix.scalar (Fin (n+1)) (σ (n+1-i))) = 0 :=
  standardCayleyHamilton1995 hq n (generators q n) (generators_satisfy q n) hdiag hw

/-- The determinant-one generating matrix is invertible. -/
theorem generators_isUnit {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0) : IsUnit (generators q n) := by
  apply standardMatrix_isUnit_of_det_isUnit hq n (generators q n) (generators_satisfy q n) hdiag hw
  rw [determinant_generators]
  exact isUnit_one

/-- The characteristic identity with its determinant-one constant coefficient displayed. -/
theorem cayleyHamilton1995_scalarConstant {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n+1 → newtonWeight q j ≠ 0) :
    let L := generators q n
    let σ := standardMinor1995 q n (standardMatrixWord q n L)
    (∑ i ∈ Finset.range (n+1), (-L) ^ (i+1) * Matrix.scalar (Fin (n+1)) (σ (n+1-(i+1)))) +
      Matrix.scalar (Fin (n+1)) (algebraMap K (Algebra q n) (q ^ n)) = 0 := by
  have h := cayleyHamilton1995 hq n hdiag hw
  dsimp only at h
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, top_minor_generators q hq n] at h
  exact h

/-- A scalar representation makes the determinant-one quotient nontrivial
when the scalar field contains an `(n+1)`-st root of `q^n`. -/
theorem nontrivial_of_root {q : K} (hq : q ≠ 0) (n : ℕ) (hdiag : q + q⁻¹ ≠ 0)
    (hw : ∀ i, 0 < i → i ≤ n+1 → newtonWeight q i ≠ 0)
    (ρ : K) (hρ : ρ ^ (n+1) = q ^ n) : Nontrivial (Algebra q n) := by
  let t := ρ / (-q⁻¹) ^ n
  let L := Matrix.scalar (Fin (n+1)) t
  have hL : Reflection.Satisfies (braiding q n) L := standardScalar_satisfies q t n
  have hDet : standardDeterminant1995 q n L = 1 := by
    change standardDeterminant1995 q n (Matrix.scalar (Fin (n+1)) t) = 1
    rw [standardDeterminant1995_scalar hq n t hdiag hw]
    change (q ^ n)⁻¹ * ((ρ / (-q⁻¹) ^ n) * (-q⁻¹) ^ n) ^ (n+1) = 1
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hq))), hρ,
      inv_mul_cancel₀ (pow_ne_zero _ hq)]
  let f := lift q n L hL hDet
  apply nontrivial_of_ne (0 : Algebra q n) 1
  intro h
  exact zero_ne_one (by simpa only [map_zero, map_one] using congrArg f h)

end SpecialLinear

end QuantumCharacteristicIdentities
