module

public import QuantumCharacteristicIdentities.Reflection
public import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The universal RTT bialgebra

The defining relation uses the braided matrix. Matrix multiplication across
the two commuting copies of the generators defines the coproduct.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.RTT

open scoped BigOperators TensorProduct

variable {K I A B : Type*} [CommRing K] [Fintype I] [DecidableEq I]

/-- Tensor matrix with products in the displayed order, over a possibly
noncommutative coefficient ring. -/
def pairMatrix [Mul A] (X Y : Matrix I I A) : Matrix (I × I) (I × I) A :=
  fun a b => X a.1 b.1 * Y a.2 b.2

section MatrixRelations

variable [Ring A] [Algebra K A] [Ring B] [Algebra K B]

omit [Fintype I] [DecidableEq I] in
theorem pairMatrix_map (X Y : Matrix I I A) (f : A →ₐ[K] B) :
    (pairMatrix X Y).map f = pairMatrix (X.map f) (Y.map f) := by
  ext
  simp [pairMatrix]

omit [Fintype I] in
@[simp] theorem pairMatrix_one : pairMatrix (1 : Matrix I I A) 1 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;> simp [pairMatrix, Matrix.one_apply, h₁, h₂]

omit [DecidableEq I] in
theorem pairMatrix_mul_of_commute (X₁ X₂ Y₁ Y₂ : Matrix I I A)
    (h : ∀ i j k l, Commute (X₂ i j) (Y₁ k l)) :
    pairMatrix (X₁ * Y₁) (X₂ * Y₂) = pairMatrix X₁ X₂ * pairMatrix Y₁ Y₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [pairMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = X₁ a i * (Y₁ i c * X₂ b j) * Y₂ j d := by simp only [mul_assoc]
    _ = _ := by rw [← (h b j i c).eq]; simp only [mul_assoc]

/-- The braided form of the RTT equation (2.3). -/
def Satisfies (R : Matrix (I × I) (I × I) K) (T : Matrix I I A) : Prop :=
  Commute (Reflection.scalarMatrix R) (pairMatrix T T)

theorem Satisfies.map {R : Matrix (I × I) (I × I) K} {X : Matrix I I A}
    (h : Satisfies R X) (f : A →ₐ[K] B) : Satisfies R (X.map f) := by
  unfold Satisfies at h ⊢
  simpa only [AlgHom.mapMatrix_apply, Reflection.scalarMatrix_map, pairMatrix_map] using
    h.map f.mapMatrix

omit [DecidableEq I] in
theorem Satisfies.mul_of_commute {R : Matrix (I × I) (I × I) K} {X Y : Matrix I I A}
    (hX : Satisfies R X) (hY : Satisfies R Y) (h : ∀ i j k l, Commute (X i j) (Y k l)) :
    Satisfies R (X * Y) := by
  unfold Satisfies at *
  rw [pairMatrix_mul_of_commute _ _ _ _ h]
  exact hX.mul_right hY

theorem one_satisfies (R : Matrix (I × I) (I × I) K) : Satisfies R (1 : Matrix I I A) := by
  simp [Satisfies, Commute.one_right]

end MatrixRelations

def relationLeft {A : Type*} [Ring A] [_root_.Algebra K A]
    (R : Matrix (I × I) (I × I) K) (T : Matrix I I A) : Matrix (I × I) (I × I) A :=
  Reflection.scalarMatrix R * pairMatrix T T

def relationRight {A : Type*} [Ring A] [_root_.Algebra K A]
    (R : Matrix (I × I) (I × I) K) (T : Matrix I I A) : Matrix (I × I) (I × I) A :=
  pairMatrix T T * Reflection.scalarMatrix R

/-- The entrywise pairs of the braided RTT relation. -/
inductive DefiningRelation (R : Matrix (I × I) (I × I) K) :
    FreeAlgebra K (I × I) → FreeAlgebra K (I × I) → Prop
  | entry (i j : I × I) : DefiningRelation R
      (relationLeft R (Reflection.freeGenerators K I) i j)
      (relationRight R (Reflection.freeGenerators K I) i j)

def congruence (R : Matrix (I × I) (I × I) K) : RingCon (FreeAlgebra K (I × I)) :=
  ringConGen (DefiningRelation R)

abbrev Algebra (R : Matrix (I × I) (I × I) K) := (congruence R).Quotient

def quotientHom (R : Matrix (I × I) (I × I) K) : FreeAlgebra K (I × I) →ₐ[K] Algebra R :=
  (congruence R).mkₐ K

/-- The universal RTT matrix. -/
def generators (R : Matrix (I × I) (I × I) K) : Matrix I I (Algebra R) :=
  (Reflection.freeGenerators K I).map (quotientHom R)

omit [DecidableEq I] in
theorem generators_satisfy (R : Matrix (I × I) (I × I) K) : Satisfies R (generators R) := by
  change Reflection.scalarMatrix R * pairMatrix (generators R) (generators R) =
    pairMatrix (generators R) (generators R) * Reflection.scalarMatrix R
  rw [generators, ← pairMatrix_map, ← Reflection.scalarMatrix_map _ (quotientHom R),
    ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j
  exact Quotient.sound (RingConGen.Rel.of _ _ (.entry i j))

section UniversalProperty

variable [Ring A] [_root_.Algebra K A]

/-- An RTT matrix gives a unique representation of the RTT algebra. -/
def lift (R : Matrix (I × I) (I × I) K) (T : Matrix I I A) (h : Satisfies R T) : Algebra R →ₐ[K] A :=
  (congruence R).liftₐ (FreeAlgebra.lift K (fun i : I × I => T i.1 i.2)) <| by
    rw [congruence, RingCon.ringConGen_le]
    intro a b hab
    obtain ⟨i, j⟩ := hab
    rw [RingCon.ker_apply]
    let f := FreeAlgebra.lift K (fun k : I × I => T k.1 k.2)
    have he : (Reflection.freeGenerators K I).map f = T := by
      ext a b
      exact FreeAlgebra.lift_ι_apply _ (a, b)
    have hm : (Reflection.scalarMatrix R *
        pairMatrix (Reflection.freeGenerators K I) (Reflection.freeGenerators K I)).map f =
        (pairMatrix (Reflection.freeGenerators K I) (Reflection.freeGenerators K I) *
          Reflection.scalarMatrix R).map f := by
      rw [Matrix.map_mul, Matrix.map_mul, Reflection.scalarMatrix_map, pairMatrix_map, he]
      exact h.eq
    exact congrArg (fun M : Matrix (I × I) (I × I) A => M i j) hm

omit [DecidableEq I] in
@[simp] theorem lift_generators (R : Matrix (I × I) (I × I) K) (T : Matrix I I A)
    (h : Satisfies R T) (i j : I) : lift R T h (generators R i j) = T i j :=
  (RingCon.liftₐ_mk _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ (i, j))

end UniversalProperty

omit [DecidableEq I] in
theorem hom_ext {A : Type*} [Semiring A] [_root_.Algebra K A]
    (R : Matrix (I × I) (I × I) K) {f g : Algebra R →ₐ[K] A}
    (h : ∀ i j, f (generators R i j) = g (generators R i j)) : f = g := by
  apply RingCon.Quotient.hom_extₐ
  apply FreeAlgebra.hom_ext
  funext i
  exact h i.1 i.2

/-- Coproduct on the universal RTT algebra. -/
def coproduct (R : Matrix (I × I) (I × I) K) : Algebra R →ₐ[K] Algebra R ⊗[K] Algebra R :=
  let X := (generators R).map (Algebra.TensorProduct.includeLeft (R := K) (B := Algebra R))
  let Y := (generators R).map (Algebra.TensorProduct.includeRight (R := K) (A := Algebra R))
  lift R (X * Y) <| ((generators_satisfy R).map _).mul_of_commute ((generators_satisfy R).map _) <|
    fun i j k l => (Commute.one_right (generators R i j)).tmul (Commute.one_left (generators R k l))

@[simp] theorem coproduct_generators (R : Matrix (I × I) (I × I) K) (i j : I) :
    coproduct R (generators R i j) = ∑ k, generators R i k ⊗ₜ[K] generators R k j := by
  rw [coproduct, lift_generators, Matrix.mul_apply]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Counit on the universal RTT algebra. -/
def counit (R : Matrix (I × I) (I × I) K) : Algebra R →ₐ[K] K :=
  lift R 1 (one_satisfies R)

@[simp] theorem counit_generators (R : Matrix (I × I) (I × I) K) (i j : I) :
    counit R (generators R i j) = (1 : Matrix I I K) i j :=
  lift_generators R _ _ _ _

/-- The RTT algebra equipped with its matrix bialgebra structure. -/
instance (R : Matrix (I × I) (I × I) K) : Bialgebra K (Algebra R) :=
  letI : Ring (Algebra R) := inferInstance
  letI : _root_.Algebra K (Algebra R) := inferInstance
  Bialgebra.ofAlgHom (coproduct R) (counit R)
    (by
      apply hom_ext (A := Algebra R ⊗[K] (Algebra R ⊗[K] Algebra R)) R
      intro i j
      simp [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      exact Finset.sum_comm)
    (by
      apply hom_ext (A := K ⊗[K] Algebra R) R
      intro i j
      simp only [AlgHom.comp_apply, coproduct_generators, map_sum, Algebra.TensorProduct.map_tmul,
        counit_generators, AlgHom.id_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp)
    (by
      apply hom_ext (A := Algebra R ⊗[K] K) R
      intro i j
      simp only [AlgHom.comp_apply, coproduct_generators, map_sum, Algebra.TensorProduct.map_tmul,
        counit_generators, AlgHom.id_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · simp)

end QuantumCharacteristicIdentities.RTT
