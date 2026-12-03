module

public import QuantumCharacteristicIdentities.SemiclassicalDiagonal

/-! # Specialization of the universal standard reflection algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities

open scoped LaurentPolynomial

variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

noncomputable section

/-- Specialize the Laurent parameter to a nonzero scalar, preserving the universal generators. -/
def standardLaurentSpecialize (q : Kˣ) :
    Reflection.Algebra (standardLaurentBraid (K := K) (I := I)) →+*
      Reflection.Algebra (standardR (ι := I) (q : K)) := by
  let A := Reflection.Algebra (standardR (ι := I) (q : K))
  letI : Algebra K[T;T⁻¹] A := Algebra.compHom A (LaurentPolynomial.eval₂ (RingHom.id K) q)
  have h : Reflection.scalarMatrix (A := A) (standardLaurentBraid (K := K) (I := I)) =
      Reflection.scalarMatrix (A := A) (standardR (ι := I) (q : K)) := by
    ext i j
    exact congrArg (fun M : Matrix (I × I) (I × I) K => algebraMap K A (M i j))
      (standardLaurentBraid_evaluate q)
  refine (Reflection.lift _ (Reflection.generators (standardR (ι := I) (q : K))) ?_).toRingHom
  unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight
  rw [h]
  exact Reflection.generators_satisfy (standardR (ι := I) (q : K))

@[simp]
theorem standardLaurentSpecialize_generators (q : Kˣ) (i j : I) :
    standardLaurentSpecialize q (Reflection.generators (standardLaurentBraid (K := K) (I := I)) i j) =
      Reflection.generators (standardR (ι := I) (q : K)) i j := by
  let A := Reflection.Algebra (standardR (ι := I) (q : K))
  let _ : Algebra K[T;T⁻¹] A := Algebra.compHom A (LaurentPolynomial.eval₂ (RingHom.id K) q)
  exact Reflection.lift_generators _ _ _ i j

theorem standardLaurentSpecialize_scalar (q : Kˣ) (f : K[T;T⁻¹]) :
    standardLaurentSpecialize q
        (algebraMap K[T;T⁻¹] (Reflection.Algebra (standardLaurentBraid (K := K) (I := I))) f) =
      algebraMap K (Reflection.Algebra (standardR (ι := I) (q : K)))
        ((LaurentPolynomial.eval₂ (RingHom.id K) q) f) := by
  let A := Reflection.Algebra (standardR (ι := I) (q : K))
  let _ : Algebra K[T;T⁻¹] A := Algebra.compHom A (LaurentPolynomial.eval₂ (RingHom.id K) q)
  unfold standardLaurentSpecialize
  exact AlgHom.commutes _ f

@[simp]
theorem standardLaurentSpecialize_constant (q : Kˣ) (k : K) :
    standardLaurentSpecialize q (algebraMap K[T;T⁻¹]
        (Reflection.Algebra (standardLaurentBraid (K := K) (I := I))) (LaurentPolynomial.C k)) =
      algebraMap K (Reflection.Algebra (standardR (ι := I) (q : K))) k := by
  rw [standardLaurentSpecialize_scalar, LaurentPolynomial.eval₂_C, RingHom.id_apply]

theorem standardLaurentSpecialize_surjective (q : Kˣ) :
    Function.Surjective (standardLaurentSpecialize (I := I) q) := by
  let R := standardR (ι := I) (q : K)
  intro z
  obtain ⟨a, rfl⟩ : ∃ a, Reflection.quotientHom R a = z :=
    (Reflection.congruence R).mkₐ_surjective z
  induction a using FreeAlgebra.induction with
  | grade0 k =>
    exact ⟨algebraMap K[T;T⁻¹] _ (LaurentPolynomial.C k), by
      rw [standardLaurentSpecialize_constant, AlgHom.commutes]⟩
  | grade1 i =>
    exact ⟨Reflection.generators (standardLaurentBraid (K := K) (I := I)) i.1 i.2,
      standardLaurentSpecialize_generators q i.1 i.2⟩
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩

end

end QuantumCharacteristicIdentities
