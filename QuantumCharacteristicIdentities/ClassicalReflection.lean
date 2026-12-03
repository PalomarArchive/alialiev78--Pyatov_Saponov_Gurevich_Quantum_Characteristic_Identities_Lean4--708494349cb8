module

public import QuantumCharacteristicIdentities.ClassicalLimit
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # The classical reflection-equation algebra -/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {K I A : Type*} [Field K] [LinearOrder I] [Fintype I] [Ring A] [Algebra K A]

/-- At `q = 1`, the standard reflection equation is pairwise commutativity
of the matrix entries, over any associative coefficient algebra. -/
theorem standardR_one_satisfies_iff (L : Matrix I I A) :
    Reflection.Satisfies (standardR (1 : K)) L ↔ ∀ i j a b, Commute (L i j) (L a b) := by
  unfold Reflection.Satisfies Reflection.relationLeft Reflection.relationRight
  rw [mul_assoc (Reflection.firstLeg L), mul_assoc (Reflection.firstLeg L),
    conjugate_firstLeg_standardR_one]
  change Trace.liftSecond L * Trace.liftFirst L = Trace.liftFirst L * Trace.liftSecond L ↔ _
  rw [← RTT.pairMatrix_eq_liftFirst_mul_liftSecond]
  constructor
  · intro h i j a b
    have he := congrArg (fun M : Matrix (I × I) (I × I) A => M (i, a) (j, b)) h
    rw [RTT.liftSecond_mul_liftFirst_apply, RTT.pairMatrix] at he
    exact he.symm
  · intro h
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [RTT.liftSecond_mul_liftFirst_apply, RTT.pairMatrix]
    exact (h i j a b).symm

/-- Evaluate the reflection generators at the coordinate functions of a matrix. -/
noncomputable def classicalCoordinateHom : Reflection.Algebra (standardR (ι := I) (1 : K)) →ₐ[K]
    MvPolynomial (I × I) K :=
  Reflection.lift (standardR (1 : K)) (fun i j => MvPolynomial.X (i, j))
    (standardReflection_one _)

@[simp] theorem classicalCoordinateHom_generators (i j : I) :
    classicalCoordinateHom (K := K) (Reflection.generators (standardR (1 : K)) i j) =
      MvPolynomial.X (i, j) := Reflection.lift_generators _ _ _ _ _

open scoped IsMulCommutative in
/-- The universal algebra at `q = 1` is the polynomial coordinate ring of
matrices. The isomorphism takes each reflection generator to its coordinate. -/
noncomputable def classicalReflectionEquiv :
    Reflection.Algebra (standardR (ι := I) (1 : K)) ≃ₐ[K] MvPolynomial (I × I) K := by
  let R := standardR (ι := I) (1 : K)
  let L := Reflection.generators R
  let S := Algebra.adjoin K (Set.range fun u : I × I => L u.1 u.2)
  have hcomm := (standardR_one_satisfies_iff L).mp (Reflection.generators_satisfy R)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨a, b⟩, rfl⟩ _
    exact hcomm i j a b)
  let Y (u : I × I) : S := ⟨L u.1 u.2, Algebra.subset_adjoin (Set.mem_range_self u)⟩
  let g := S.val.comp (MvPolynomial.aeval Y)
  have hg (i j : I) : g (MvPolynomial.X (i, j)) = L i j := by
    simp [g, Y]
  refine AlgEquiv.ofAlgHom classicalCoordinateHom g ?_ ?_
  · apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    rw [AlgHom.comp_apply, hg]
    exact classicalCoordinateHom_generators i j
  · apply Reflection.hom_ext
    intro i j
    rw [AlgHom.comp_apply, classicalCoordinateHom_generators]
    exact hg i j

@[simp] theorem classicalReflectionEquiv_generators (i j : I) :
    classicalReflectionEquiv (K := K) (Reflection.generators (standardR (1 : K)) i j) =
      MvPolynomial.X (i, j) := classicalCoordinateHom_generators i j

end QuantumCharacteristicIdentities
