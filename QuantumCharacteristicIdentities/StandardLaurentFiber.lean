module

public import QuantumCharacteristicIdentities.StandardLaurentSpecialization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Div

/-! # Exact fibers of the standard reflection equation algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial Polynomial

noncomputable section

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

/-- The scalar whose vanishing specializes the Laurent parameter to `q`. -/
def laurentParameterDifference (q : Kˣ) : K[T;T⁻¹] :=
  LaurentPolynomial.T 1 - LaurentPolynomial.C (q : K)

omit [Fintype I] [LinearOrder I] in
theorem laurentParameterDifference_eval (q : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) q (laurentParameterDifference q) = 0 := by
  simp [laurentParameterDifference, LaurentPolynomial.eval₂_C]

omit [Fintype I] [LinearOrder I] in
/-- A Laurent polynomial vanishes at `q` exactly when `T - q` divides it. -/
theorem laurentParameterDifference_dvd_iff (q : Kˣ) (f : K[T;T⁻¹]) :
    laurentParameterDifference q ∣ f ↔ LaurentPolynomial.eval₂ (RingHom.id K) q f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [map_mul, laurentParameterDifference_eval, zero_mul]
  · induction f using LaurentPolynomial.induction_on_mul_T with
    | _ f n =>
      intro h
      have hf : f.IsRoot (q : K) := by
        rw [map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T] at h
        exact (mul_eq_zero.mp h).resolve_right (Units.ne_zero _)
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hf
      rw [hg, map_mul, mul_assoc]
      exact ⟨g.toLaurent * LaurentPolynomial.T (-n), by
        simp [laurentParameterDifference]⟩

/-- The reflection equation algebra over the Laurent parameter ring. -/
abbrev StandardLaurentReflection (K I : Type*) [Field K] [Fintype I] [LinearOrder I] :=
  Reflection.Algebra (standardLaurentBraid (K := K) (I := I))

/-- The principal central ideal imposing the parameter value `q`. -/
def standardLaurentFiberIdeal (q : Kˣ) : Ideal (StandardLaurentReflection K I) :=
  Ideal.span {algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) (laurentParameterDifference q)}

instance (q : Kˣ) : (standardLaurentFiberIdeal (I := I) q).IsTwoSided where
  mul_mem_of_left := by
    intro x y hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨a * y, by rw [mul_assoc, mul_assoc, Algebra.commutes]⟩

local instance : Algebra K (StandardLaurentReflection K I) :=
  Algebra.compHom _ LaurentPolynomial.C

/-- A scalar in the fiber is its Laurent evaluation, viewed as a field scalar. -/
theorem standardLaurentFiber_scalar (q : Kˣ) (f : K[T;T⁻¹]) :
    Ideal.Quotient.mk (standardLaurentFiberIdeal (I := I) q)
        (algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) f) =
      algebraMap K (StandardLaurentReflection K I ⧸ standardLaurentFiberIdeal q)
        (LaurentPolynomial.eval₂ (RingHom.id K) q f) := by
  let k := LaurentPolynomial.eval₂ (RingHom.id K) q f
  have hd : laurentParameterDifference q ∣ f - LaurentPolynomial.C k := by
    apply (laurentParameterDifference_dvd_iff _ _).mpr
    simp [k, LaurentPolynomial.eval₂_C]
  obtain ⟨g, hg⟩ := hd
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk _ (algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) f) -
    Ideal.Quotient.mk _ (algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) (LaurentPolynomial.C k)) = 0
  rw [← map_sub, ← map_sub, hg]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton'.mpr
  exact ⟨algebraMap K[T;T⁻¹] _ g, by rw [← map_mul, mul_comm, map_mul]⟩

/-- Specialization as a homomorphism over the original field. -/
def laurentSpecializeAlg (q : Kˣ) :
    StandardLaurentReflection K I →ₐ[K] Reflection.Algebra (standardR (ι := I) (q : K)) :=
  { standardLaurentSpecialize q with
    commutes' := standardLaurentSpecialize_constant q }

/-- Specialization descends to the quotient by `T - q`. -/
def fromLaurentFiber (q : Kˣ) :
    (StandardLaurentReflection K I ⧸ standardLaurentFiberIdeal q) →ₐ[K]
      Reflection.Algebra (standardR (ι := I) (q : K)) :=
  Ideal.Quotient.liftₐ _ (laurentSpecializeAlg q) (by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul]
    change _ * standardLaurentSpecialize q
      (algebraMap K[T;T⁻¹] (StandardLaurentReflection K I) (laurentParameterDifference q)) = 0
    rw [standardLaurentSpecialize_scalar, laurentParameterDifference_eval, map_zero, mul_zero])

/-- The quotient generators solve the specialized reflection equation. -/
def toLaurentFiber (q : Kˣ) :
    Reflection.Algebra (standardR (ι := I) (q : K)) →ₐ[K]
      (StandardLaurentReflection K I ⧸ standardLaurentFiberIdeal q) := by
  let J := standardLaurentFiberIdeal (I := I) q
  let g := Ideal.Quotient.mkₐ K[T;T⁻¹] J
  let L := (Reflection.generators (standardLaurentBraid (K := K) (I := I))).map g
  have h : Reflection.Satisfies (standardLaurentBraid (K := K) (I := I)) L :=
    (Reflection.generators_satisfy _).map g
  have hm : Reflection.scalarMatrix (A := StandardLaurentReflection K I ⧸ J)
        (standardLaurentBraid (K := K) (I := I)) =
      Reflection.scalarMatrix (A := StandardLaurentReflection K I ⧸ J)
        (standardR (ι := I) (q : K)) := by
    ext i j
    rw [Reflection.scalarMatrix, Reflection.scalarMatrix, Matrix.map_apply, Matrix.map_apply]
    rw [show algebraMap K[T;T⁻¹] (StandardLaurentReflection K I ⧸ J)
        (standardLaurentBraid (K := K) (I := I) i j) = _ from standardLaurentFiber_scalar q _]
    exact congrArg (fun M : Matrix (I × I) (I × I) K =>
      algebraMap K (StandardLaurentReflection K I ⧸ J) (M i j)) (standardLaurentBraid_evaluate q)
  refine Reflection.lift _ L ?_
  unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight at h ⊢
  rwa [hm] at h

theorem fromLaurentFiber_mk (q : Kˣ) (x : StandardLaurentReflection K I) :
    fromLaurentFiber q (Ideal.Quotient.mk _ x) = standardLaurentSpecialize q x := rfl

theorem toLaurentFiber_generator (q : Kˣ) (i j : I) :
    toLaurentFiber q (Reflection.generators (standardR (q : K)) i j) =
      Ideal.Quotient.mk _
        (Reflection.generators (standardLaurentBraid (K := K) (I := I)) i j) := by
  unfold toLaurentFiber
  apply Reflection.lift_generators

/-- The quotient at `T = q` is the universal standard reflection algebra at `q`. -/
def standardLaurentFiberEquiv (q : Kˣ) :
    (StandardLaurentReflection K I ⧸ standardLaurentFiberIdeal q) ≃ₐ[K]
      Reflection.Algebra (standardR (ι := I) (q : K)) := by
  refine AlgEquiv.ofAlgHom (fromLaurentFiber q) (toLaurentFiber q) ?_ ?_
  · apply Reflection.hom_ext
    intro i j
    change fromLaurentFiber q (toLaurentFiber q (Reflection.generators _ i j)) = _
    rw [toLaurentFiber_generator, fromLaurentFiber_mk, standardLaurentSpecialize_generators]
    rfl
  · apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change toLaurentFiber q (fromLaurentFiber q (Ideal.Quotient.mk _ x)) = _
    rw [fromLaurentFiber_mk]
    obtain ⟨a, ha⟩ : ∃ a, Reflection.quotientHom (standardLaurentBraid (K := K) (I := I)) a = x :=
      (Reflection.congruence (standardLaurentBraid (K := K) (I := I))).mkₐ_surjective x
    rw [← ha, AlgHom.id_apply]
    clear ha x
    induction a using FreeAlgebra.induction with
    | grade0 k =>
      rw [AlgHom.commutes, standardLaurentSpecialize_scalar, AlgHom.commutes,
        standardLaurentFiber_scalar]
    | grade1 a =>
      change toLaurentFiber q (standardLaurentSpecialize q (Reflection.generators _ a.1 a.2)) = _
      rw [standardLaurentSpecialize_generators, toLaurentFiber_generator]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul a b ha hb => simp only [map_mul, ha, hb]

@[simp]
theorem standardLaurentFiberEquiv_mk (q : Kˣ) (x : StandardLaurentReflection K I) :
    standardLaurentFiberEquiv q (Ideal.Quotient.mk _ x) = standardLaurentSpecialize q x := rfl

/-- Specialization imposes exactly the principal relation `T = q`. -/
theorem standardLaurentSpecialize_ker (q : Kˣ) :
    RingHom.ker (standardLaurentSpecialize (I := I) q) = standardLaurentFiberIdeal q := by
  ext x
  rw [RingHom.mem_ker, ← standardLaurentFiberEquiv_mk q x,
    map_eq_zero_iff _ (standardLaurentFiberEquiv q).injective, Ideal.Quotient.eq_zero_iff_mem]

end

end QuantumCharacteristicIdentities
