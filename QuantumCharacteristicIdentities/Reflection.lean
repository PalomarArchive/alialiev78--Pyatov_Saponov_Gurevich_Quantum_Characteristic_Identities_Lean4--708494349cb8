module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Data.Matrix.Diagonal

/-!
# The universal reflection equation algebra

The entries of the generating matrix are freely generated over the scalar
ring, subject to the entries of `R L₁ R L₁ = L₁ R L₁ R`.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Reflection

variable {K I A B : Type*} [DecidableEq I] [Fintype I] [CommRing K]

/-- An algebra-valued matrix acting on the first tensor position. -/
def firstLeg [Zero A] (L : Matrix I I A) : Matrix (I × I) (I × I) A :=
  fun i j => if i.2 = j.2 then L i.1 j.1 else 0

/-- A scalar matrix viewed over the coefficient algebra. -/
def scalarMatrix [Ring A] [Algebra K A] {J : Type*} (R : Matrix J J K) : Matrix J J A :=
  R.map (algebraMap K A)

section Algebra

variable [Ring A] [Algebra K A] [Ring B] [Algebra K B]

omit [Fintype I] in
theorem firstLeg_map (L : Matrix I I A) (f : A →ₐ[K] B) :
    (firstLeg L).map f = firstLeg (L.map f) := by
  ext i j
  by_cases h : i.2 = j.2 <;> simp [firstLeg, h]

theorem scalarMatrix_map {J : Type*} (R : Matrix J J K) (f : A →ₐ[K] B) :
    (scalarMatrix (A := A) R).map f = scalarMatrix (A := B) R := by
  ext i j
  simp [scalarMatrix]

def relationLeft (R : Matrix (I × I) (I × I) K) (L : Matrix I I A) :
    Matrix (I × I) (I × I) A :=
  scalarMatrix R * firstLeg L * scalarMatrix R * firstLeg L

def relationRight (R : Matrix (I × I) (I × I) K) (L : Matrix I I A) :
    Matrix (I × I) (I × I) A :=
  firstLeg L * scalarMatrix R * firstLeg L * scalarMatrix R

def Satisfies (R : Matrix (I × I) (I × I) K) (L : Matrix I I A) : Prop :=
  relationLeft R L = relationRight R L

theorem relationLeft_map (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (f : A →ₐ[K] B) : (relationLeft R L).map f = relationLeft R (L.map f) := by
  simp only [relationLeft, Matrix.map_mul (f := f), firstLeg_map, scalarMatrix_map]

theorem relationRight_map (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (f : A →ₐ[K] B) : (relationRight R L).map f = relationRight R (L.map f) := by
  simp only [relationRight, Matrix.map_mul (f := f), firstLeg_map, scalarMatrix_map]

theorem Satisfies.map {R : Matrix (I × I) (I × I) K} {L : Matrix I I A}
    (h : Satisfies R L) (f : A →ₐ[K] B) : Satisfies R (L.map f) := by
  unfold Satisfies at h ⊢
  rw [← relationLeft_map, h, relationRight_map]

end Algebra

variable (K I) in
def freeGenerators : Matrix I I (FreeAlgebra K (I × I)) :=
  fun i j => FreeAlgebra.ι K (i, j)

/-- The defining equations are the entrywise pairs of the reflection equation. -/
inductive DefiningRelation (R : Matrix (I × I) (I × I) K) :
    FreeAlgebra K (I × I) → FreeAlgebra K (I × I) → Prop
  | entry (i j : I × I) : DefiningRelation R
      (relationLeft R (freeGenerators K I) i j) (relationRight R (freeGenerators K I) i j)

def congruence (R : Matrix (I × I) (I × I) K) : RingCon (FreeAlgebra K (I × I)) :=
  ringConGen (DefiningRelation R)

abbrev Algebra (R : Matrix (I × I) (I × I) K) := (congruence R).Quotient

def quotientHom (R : Matrix (I × I) (I × I) K) : FreeAlgebra K (I × I) →ₐ[K] Algebra R :=
  (congruence R).mkₐ K

/-- The matrix of universal generators in the quotient. -/
def generators (R : Matrix (I × I) (I × I) K) : Matrix I I (Algebra R) :=
  (freeGenerators K I).map (quotientHom R)

theorem generators_satisfy (R : Matrix (I × I) (I × I) K) : Satisfies R (generators R) := by
  unfold Satisfies generators
  rw [← relationLeft_map, ← relationRight_map]
  ext i j
  exact Quotient.sound (RingConGen.Rel.of _ _ (.entry i j))

section UniversalProperty

variable [Ring A] [_root_.Algebra K A]

omit [DecidableEq I] [Fintype I] in
private theorem freeGenerators_map_lift (L : Matrix I I A) :
    (freeGenerators K I).map (FreeAlgebra.lift K (fun i : I × I => L i.1 i.2)) = L := by
  ext i j
  exact FreeAlgebra.lift_ι_apply _ (i, j)

/-- A solution of the reflection equation yields a representation of the quotient. -/
def lift (R : Matrix (I × I) (I × I) K) (L : Matrix I I A) (h : Satisfies R L) :
    Algebra R →ₐ[K] A :=
  (congruence R).liftₐ (FreeAlgebra.lift K (fun i : I × I => L i.1 i.2)) <| by
    rw [congruence, RingCon.ringConGen_le]
    intro a b hab
    obtain ⟨i, j⟩ := hab
    rw [RingCon.ker_apply]
    let f : FreeAlgebra K (I × I) →ₐ[K] A := FreeAlgebra.lift K (fun k => L k.1 k.2)
    have he : (freeGenerators K I).map f = L := freeGenerators_map_lift L
    have hm : (relationLeft R (freeGenerators K I)).map f =
        (relationRight R (freeGenerators K I)).map f := by
      rw [relationLeft_map, relationRight_map, he]
      exact h
    have e := congrArg (fun M : Matrix (I × I) (I × I) A => M i j) hm
    exact e

@[simp] theorem lift_generators (R : Matrix (I × I) (I × I) K) (L : Matrix I I A)
    (h : Satisfies R L) (i j : I) : lift R L h (generators R i j) = L i j :=
  (RingCon.liftₐ_mk _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ (i, j))

theorem hom_ext (R : Matrix (I × I) (I × I) K) {f g : Algebra R →ₐ[K] A}
    (h : ∀ i j, f (generators R i j) = g (generators R i j)) : f = g := by
  apply RingCon.Quotient.hom_extₐ
  apply FreeAlgebra.hom_ext
  funext i
  exact h i.1 i.2

/-- The universal property of the reflection equation algebra. -/
def representationEquiv (R : Matrix (I × I) (I × I) K) :
    (Algebra R →ₐ[K] A) ≃ {L : Matrix I I A // Satisfies R L} where
  toFun f := ⟨(generators R).map f, (generators_satisfy R).map f⟩
  invFun L := lift R L.1 L.2
  left_inv _f := hom_ext _ fun i j => lift_generators _ _ _ i j
  right_inv L := Subtype.ext (Matrix.ext (lift_generators R L.1 L.2))

end UniversalProperty

/-- The zero matrix solves the homogeneous reflection equation. -/
theorem zero_satisfies (R : Matrix (I × I) (I × I) K) [Ring A] [_root_.Algebra K A] :
    Satisfies R (0 : Matrix I I A) := by
  have e : firstLeg (0 : Matrix I I A) = 0 := by
    ext
    simp [firstLeg]
  simp [Satisfies, relationLeft, relationRight, e]

/-- Setting every generator to zero defines the scalar augmentation. -/
def augmentation (R : Matrix (I × I) (I × I) K) : Algebra R →ₐ[K] K :=
  lift R 0 (zero_satisfies R)

theorem nontrivial [Nontrivial K] (R : Matrix (I × I) (I × I) K) : Nontrivial (Algebra R) := by
  apply nontrivial_of_ne (0 : Algebra R) 1
  intro e
  have h := congrArg (augmentation R) e
  simp at h

end QuantumCharacteristicIdentities.Reflection
