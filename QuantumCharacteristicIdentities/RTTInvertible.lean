module

public import QuantumCharacteristicIdentities.RTT

/-! # The universal algebra of invertible RTT matrices

The quotient has two generator matrices T and U, with the RTT relation
on T and the two inverse equations TU = UT = I.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT.Invertible

variable {K I A : Type*} [CommRing K] [Fintype I] [DecidableEq I]

abbrev Generator (I : Type*) := Bool × I × I

/-- One free generator matrix, selected by the generator family. -/
def freeMatrix (b : Bool) : Matrix I I (FreeAlgebra K (Generator I)) :=
  fun i j => FreeAlgebra.ι K (b, i, j)

/-- The universal RTT relation and the two matrix inverse relations. -/
inductive DefiningRelation (R : Matrix (I × I) (I × I) K) :
    FreeAlgebra K (Generator I) → FreeAlgebra K (Generator I) → Prop
  | rtt (i j : I × I) : DefiningRelation R
      (RTT.relationLeft R (freeMatrix false) i j) (RTT.relationRight R (freeMatrix false) i j)
  | rightInverse (i j : I) : DefiningRelation R
      ((freeMatrix false * freeMatrix true : Matrix I I (FreeAlgebra K (Generator I))) i j)
      ((1 : Matrix I I (FreeAlgebra K (Generator I))) i j)
  | leftInverse (i j : I) : DefiningRelation R
      ((freeMatrix true * freeMatrix false : Matrix I I (FreeAlgebra K (Generator I))) i j)
      ((1 : Matrix I I (FreeAlgebra K (Generator I))) i j)

def congruence (R : Matrix (I × I) (I × I) K) : RingCon (FreeAlgebra K (Generator I)) :=
  ringConGen (DefiningRelation R)

abbrev Algebra (R : Matrix (I × I) (I × I) K) := (congruence R).Quotient

def quotientHom (R : Matrix (I × I) (I × I) K) : FreeAlgebra K (Generator I) →ₐ[K] Algebra R :=
  (congruence R).mkₐ K

/-- The universal generator matrix of the invertible RTT algebra. -/
def generators (R : Matrix (I × I) (I × I) K) : Matrix I I (Algebra R) :=
  (freeMatrix false).map (quotientHom R)

/-- The inverse of the universal generator matrix. -/
def inverses (R : Matrix (I × I) (I × I) K) : Matrix I I (Algebra R) :=
  (freeMatrix true).map (quotientHom R)

theorem generators_satisfy (R : Matrix (I × I) (I × I) K) : RTT.Satisfies R (generators R) := by
  change Reflection.scalarMatrix R * pairMatrix (generators R) (generators R) =
    pairMatrix (generators R) (generators R) * Reflection.scalarMatrix R
  rw [generators, ← pairMatrix_map, ← Reflection.scalarMatrix_map _ (quotientHom R),
    ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j
  exact Quotient.sound (RingConGen.Rel.of _ _ (.rtt i j))

theorem generators_mul_inverses (R : Matrix (I × I) (I × I) K) :
    generators R * inverses R = 1 := by
  rw [generators, inverses, ← Matrix.map_mul,
    ← Matrix.map_one (quotientHom R) (map_zero _) (map_one _)]
  ext i j
  exact Quotient.sound (RingConGen.Rel.of _ _ (.rightInverse i j))

theorem inverses_mul_generators (R : Matrix (I × I) (I × I) K) :
    inverses R * generators R = 1 := by
  rw [generators, inverses, ← Matrix.map_mul,
    ← Matrix.map_one (quotientHom R) (map_zero _) (map_one _)]
  ext i j
  exact Quotient.sound (RingConGen.Rel.of _ _ (.leftInverse i j))

section Lift

variable [Ring A] [_root_.Algebra K A]

/-- Map the two free generator families to the two given matrices. -/
def freeLift (T S : Matrix I I A) : FreeAlgebra K (Generator I) →ₐ[K] A :=
  FreeAlgebra.lift K (fun (b, i, j) => if b then S i j else T i j)

omit [Fintype I] [DecidableEq I] in
private theorem map_freeMatrix (T S : Matrix I I A) (b : Bool) :
    (freeMatrix b).map (freeLift (K := K) T S) = if b then S else T := by
  cases b <;> ext i j <;> simp [freeMatrix, freeLift]

/-- An invertible RTT matrix and its inverse give a representation of
the universal invertible RTT algebra. -/
def lift (R : Matrix (I × I) (I × I) K) (T S : Matrix I I A)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) :
    Algebra R →ₐ[K] A :=
  (congruence R).liftₐ (freeLift T S) <| by
    rw [congruence, RingCon.ringConGen_le]
    intro a b hab
    rw [RingCon.ker_apply]
    let f := freeLift (K := K) T S
    have hT : (freeMatrix false).map f = T := map_freeMatrix T S false
    have hS : (freeMatrix true).map f = S := map_freeMatrix T S true
    cases hab with
    | rtt i j =>
      have hm : (RTT.relationLeft R (freeMatrix false)).map f =
          (RTT.relationRight R (freeMatrix false)).map f := by
        rw [RTT.relationLeft, RTT.relationRight, Matrix.map_mul, Matrix.map_mul,
          Reflection.scalarMatrix_map, pairMatrix_map, hT]
        exact hRTT.eq
      exact congrArg (fun M : Matrix (I × I) (I × I) A => M i j) hm
    | rightInverse i j =>
      have hm : (freeMatrix false * freeMatrix true : Matrix I I (FreeAlgebra K (Generator I))).map f =
          (1 : Matrix I I (FreeAlgebra K (Generator I))).map f := by
        rw [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f), hT, hS, hTS]
      exact congrArg (fun M : Matrix I I A => M i j) hm
    | leftInverse i j =>
      have hm : (freeMatrix true * freeMatrix false : Matrix I I (FreeAlgebra K (Generator I))).map f =
          (1 : Matrix I I (FreeAlgebra K (Generator I))).map f := by
        rw [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f), hT, hS, hST]
      exact congrArg (fun M : Matrix I I A => M i j) hm

@[simp] theorem lift_generators (R : Matrix (I × I) (I × I) K) (T S : Matrix I I A)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) (i j : I) :
    lift R T S hRTT hTS hST (generators R i j) = T i j :=
  (RingCon.liftₐ_mk _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ (false, i, j))

@[simp] theorem lift_inverses (R : Matrix (I × I) (I × I) K) (T S : Matrix I I A)
    (hRTT : RTT.Satisfies R T) (hTS : T * S = 1) (hST : S * T = 1) (i j : I) :
    lift R T S hRTT hTS hST (inverses R i j) = S i j :=
  (RingCon.liftₐ_mk _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ (true, i, j))

end Lift

theorem hom_ext [Semiring A] [_root_.Algebra K A]
    (R : Matrix (I × I) (I × I) K) {f g : Algebra R →ₐ[K] A}
    (hT : ∀ i j, f (generators R i j) = g (generators R i j))
    (hS : ∀ i j, f (inverses R i j) = g (inverses R i j)) : f = g := by
  apply RingCon.Quotient.hom_extₐ
  apply FreeAlgebra.hom_ext
  funext ⟨b, i, j⟩
  cases b
  · exact hT i j
  · exact hS i j

end QuantumCharacteristicIdentities.RTT.Invertible
