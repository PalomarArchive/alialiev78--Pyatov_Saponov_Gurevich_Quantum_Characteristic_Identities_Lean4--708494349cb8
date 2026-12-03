module

public import QuantumCharacteristicIdentities.Trace
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Closedness on a braided retract

Closure survives restricting both braid factors to a common split
idempotent, provided the braid interchanges the two placements of the
idempotent. A scalar braid on this retract then has dimension at most one.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped Kronecker BigOperators

variable {K : Type*} [Field K]

private def bend {A B C D : Type*} (R : Matrix (A × B) (C × D) K) :
    Matrix (C × A) (B × D) K :=
  fun a b => R (a.2, b.1) (a.1, b.2)

private theorem bend_mul_left_first {A B C D E : Type*} [Fintype A] [Fintype B]
    [Fintype C] [DecidableEq B] [DecidableEq C] (F : Matrix E A K)
    (R : Matrix (A × B) (C × D) K) :
    bend ((F ⊗ₖ (1 : Matrix B B K)) * R) = ((1 : Matrix C C K) ⊗ₖ F) * bend R := by
  ext ⟨c, e⟩ ⟨b, d⟩
  simp [bend, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

private theorem bend_mul_left_second {A B C D E : Type*} [Fintype A] [Fintype B]
    [Fintype D] [DecidableEq A] [DecidableEq D] (F : Matrix E B K)
    (R : Matrix (A × B) (C × D) K) :
    bend (((1 : Matrix A A K) ⊗ₖ F) * R) = bend R * (Fᵀ ⊗ₖ (1 : Matrix D D K)) := by
  ext ⟨c, a⟩ ⟨e, d⟩
  simp [bend, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, mul_comm,
    eq_comm]

private theorem bend_mul_right_first {A B C D E : Type*} [Fintype A] [Fintype C]
    [Fintype D] [DecidableEq A] [DecidableEq D] (F : Matrix C E K)
    (R : Matrix (A × B) (C × D) K) :
    bend (R * (F ⊗ₖ (1 : Matrix D D K))) = (Fᵀ ⊗ₖ (1 : Matrix A A K)) * bend R := by
  ext ⟨e, a⟩ ⟨b, d⟩
  simp [bend, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, mul_comm,
    eq_comm]

private theorem bend_mul_right_second {A B C D E : Type*} [Fintype B] [Fintype C]
    [Fintype D] [DecidableEq B] [DecidableEq C] (F : Matrix D E K)
    (R : Matrix (A × B) (C × D) K) :
    bend (R * ((1 : Matrix C C K) ⊗ₖ F)) = bend R * ((1 : Matrix B B K) ⊗ₖ F) := by
  ext ⟨c, a⟩ ⟨b, e⟩
  simp [bend, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem bend_retract (F : Matrix I J K) (G : Matrix J I K)
    (R : Matrix (I × I) (I × I) K) :
    bend ((G ⊗ₖ G) * R * (F ⊗ₖ F)) = (Fᵀ ⊗ₖ G) * bend R * (Gᵀ ⊗ₖ F) := by
  have hG : G ⊗ₖ G = (G ⊗ₖ (1 : Matrix J J K)) * ((1 : Matrix I I K) ⊗ₖ G) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hF : F ⊗ₖ F = (F ⊗ₖ (1 : Matrix I I K)) * ((1 : Matrix J J K) ⊗ₖ F) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hG, hF, Matrix.mul_assoc (G ⊗ₖ (1 : Matrix J J K)),
    ← Matrix.mul_assoc _ (F ⊗ₖ (1 : Matrix I I K)), bend_mul_right_second,
    bend_mul_right_first, bend_mul_left_first, bend_mul_left_second]
  rw [← Matrix.mul_assoc (Fᵀ ⊗ₖ (1 : Matrix J J K)), ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Restriction of a closed braiding to a retract is closed when the braid
interchanges the two placements of the associated idempotent. -/
theorem closed_braid_retract (F : Matrix I J K) (G : Matrix J I K)
    (R : Matrix (I × I) (I × I) K) (hGF : G * F = 1)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (h₁ : R * ((F * G) ⊗ₖ (1 : Matrix I I K)) = ((1 : Matrix I I K) ⊗ₖ (F * G)) * R)
    (h₂ : R * ((1 : Matrix I I K) ⊗ₖ (F * G)) = ((F * G) ⊗ₖ (1 : Matrix I I K)) * R) :
    IsUnit (Trace.firstTransposeUnbraided ((G ⊗ₖ G) * R * (F ⊗ₖ F))) := by
  let P := F * G
  let W := bend R
  let f := Gᵀ ⊗ₖ F
  let g := Fᵀ ⊗ₖ G
  have hW : IsUnit W := hclosed
  have hcomm₁ : Commute (Pᵀ ⊗ₖ (1 : Matrix I I K)) W := by
    have he := congrArg bend h₁
    rw [bend_mul_right_first, bend_mul_left_second] at he
    exact he
  have hcomm₂ : Commute ((1 : Matrix I I K) ⊗ₖ P) W := by
    have he := congrArg bend h₂
    rw [bend_mul_right_second, bend_mul_left_first] at he
    exact he.symm
  have hfg : f * g = Pᵀ ⊗ₖ P := by
    change (Gᵀ ⊗ₖ F) * (Fᵀ ⊗ₖ G) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
  have hgf : g * f = 1 := by
    change (Fᵀ ⊗ₖ G) * (Gᵀ ⊗ₖ F) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, hGF, Matrix.transpose_one,
      Matrix.one_kronecker_one]
  have hcomm : Commute (f * g) W := by
    rw [hfg, ← show (Pᵀ ⊗ₖ (1 : Matrix I I K)) * ((1 : Matrix I I K) ⊗ₖ P) = Pᵀ ⊗ₖ P by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    exact hcomm₁.mul_left hcomm₂
  change IsUnit (bend _)
  rw [bend_retract]
  change IsUnit (g * W * f)
  refine isUnit_iff_exists_inv'.mpr ⟨g * W⁻¹ * f, ?_⟩
  calc
    (g * W⁻¹ * f) * (g * W * f) = g * (W⁻¹ * ((f * g) * W)) * f := by
      simp only [Matrix.mul_assoc]
    _ = g * ((W⁻¹ * W) * (f * g)) * f := by rw [hcomm.eq, Matrix.mul_assoc W⁻¹ W]
    _ = (g * f) * (g * f) := by
      rw [Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hW), Matrix.one_mul]
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hgf, Matrix.one_mul]

omit [Fintype J] [DecidableEq J] in
/-- Closedness of a scalar braid forces its basis to have at most one element. -/
theorem card_le_one_of_closed_scalar_braid (a : K)
    (h : IsUnit (Trace.firstTransposeUnbraided (a • (1 : Matrix (I × I) (I × I) K)))) :
    Fintype.card I ≤ 1 := by
  classical
  by_contra! hc
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let W := Trace.firstTransposeUnbraided (a • (1 : Matrix (I × I) (I × I) K))
  have hrow (t : I × I) : W (i, j) t = 0 := by
    rcases t with ⟨u, v⟩
    simp [W, Trace.firstTransposeUnbraided, Prod.mk.injEq, Ne.symm hij]
  have he := congrArg (fun M : Matrix (I × I) (I × I) K => M (i, j) (i, j))
    (Matrix.mul_nonsing_inv W ((Matrix.isUnit_iff_isUnit_det W).mp h))
  simp [Matrix.mul_apply, hrow] at he

/-- A nonzero braided retract with a scalar braiding has one-dimensional
basis whenever the original braid is closed. -/
theorem card_eq_one_of_closed_scalar_retract [Nonempty J] (F : Matrix I J K) (G : Matrix J I K)
    (R : Matrix (I × I) (I × I) K) (hGF : G * F = 1)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (h₁ : R * ((F * G) ⊗ₖ (1 : Matrix I I K)) = ((1 : Matrix I I K) ⊗ₖ (F * G)) * R)
    (h₂ : R * ((1 : Matrix I I K) ⊗ₖ (F * G)) = ((F * G) ⊗ₖ (1 : Matrix I I K)) * R)
    (a : K) (hscalar : (G ⊗ₖ G) * R * (F ⊗ₖ F) = a • (1 : Matrix (J × J) (J × J) K)) :
    Fintype.card J = 1 := by
  have h := closed_braid_retract F G R hGF hclosed h₁ h₂
  rw [hscalar] at h
  exact le_antisymm (card_le_one_of_closed_scalar_braid a h) (Fintype.card_pos (α := J))

omit [Fintype J] [DecidableEq J] in
/-- A finite matrix idempotent splits through a matrix space indexed by a
basis of its image. -/
theorem matrix_idempotent_split (P : Matrix I I K) (hP : P * P = P) :
    let J := Fin (Module.finrank K (LinearMap.range P.mulVecLin))
    ∃ (F : Matrix I J K) (G : Matrix J I K), G * F = 1 ∧ F * G = P := by
  let D := LinearMap.range P.mulVecLin
  let J := Fin (Module.finrank K D)
  let e : D ≃ₗ[K] (J → K) := (Module.finBasis K D).equivFun
  let f : (J → K) →ₗ[K] (I → K) := D.subtype.comp e.symm.toLinearMap
  let g : (I → K) →ₗ[K] (J → K) := e.toLinearMap.comp P.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have hgf : g.comp f = LinearMap.id := by
      apply LinearMap.ext
      intro x
      change e (P.mulVecLin.rangeRestrict (e.symm x).1) = x
      have hf : P.mulVecLin.rangeRestrict (e.symm x).1 = e.symm x := by
        apply Subtype.ext
        obtain ⟨v, hv⟩ := (e.symm x).2
        change P *ᵥ (e.symm x).1 = (e.symm x).1
        rw [← show P *ᵥ v = (e.symm x).1 from hv, Matrix.mulVec_mulVec, hP]
      rw [hf, e.apply_symm_apply]
    rw [hgf]
    exact LinearMap.toMatrix'_one
  · rw [← LinearMap.toMatrix'_comp]
    have hfg : f.comp g = P.mulVecLin := by
      apply LinearMap.ext
      intro x
      change (e.symm (e (P.mulVecLin.rangeRestrict x))).1 = P *ᵥ x
      rw [e.symm_apply_apply]
      rfl
    rw [hfg]
    exact LinearMap.toMatrix'_toLin' P

omit [Fintype J] [DecidableEq J] in
/-- A nonzero idempotent has rank one if a closed ambient crossing swaps
its placements and acts scalarly on the product of the two images. -/
theorem finrank_range_eq_one_of_closed_block_scalar (P : Matrix I I K) (hP : P * P = P)
    (hne : P ≠ 0) (R : Matrix (I × I) (I × I) K)
    (hclosed : IsUnit (Trace.firstTransposeUnbraided R))
    (h₁ : R * (P ⊗ₖ (1 : Matrix I I K)) = ((1 : Matrix I I K) ⊗ₖ P) * R)
    (h₂ : R * ((1 : Matrix I I K) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix I I K)) * R)
    (a : K) (hscalar : R * (P ⊗ₖ P) = a • (P ⊗ₖ P)) :
    Module.finrank K (LinearMap.range P.mulVecLin) = 1 := by
  let J := Fin (Module.finrank K (LinearMap.range P.mulVecLin))
  have hpos : 0 < Module.finrank K (LinearMap.range P.mulVecLin) := by
    by_contra! h
    apply hne
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_zero, ← LinearMap.range_eq_bot]
    exact Submodule.finrank_eq_zero.mp (by omega)
  have : Nonempty J := ⟨⟨0, hpos⟩⟩
  obtain ⟨F : Matrix I J K, G : Matrix J I K, hGF, hFG⟩ := matrix_idempotent_split P hP
  have hPF : P * F = F := by rw [← hFG, Matrix.mul_assoc, hGF, Matrix.mul_one]
  have hfix : (P ⊗ₖ P) * (F ⊗ₖ F) = F ⊗ₖ F := by rw [← Matrix.mul_kronecker_mul, hPF]
  have hsplit : (G ⊗ₖ G) * (F ⊗ₖ F) = 1 := by
    rw [← Matrix.mul_kronecker_mul, hGF, Matrix.one_kronecker_one]
  have hR : (G ⊗ₖ G) * R * (F ⊗ₖ F) = a • (1 : Matrix (J × J) (J × J) K) := by
    calc
      _ = (G ⊗ₖ G) * (R * (P ⊗ₖ P)) * (F ⊗ₖ F) := by
        simp only [Matrix.mul_assoc, hfix]
      _ = a • (1 : Matrix (J × J) (J × J) K) := by
        rw [hscalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hfix, hsplit]
  rw [← hFG] at h₁ h₂
  simpa only [J, Fintype.card_fin] using
    card_eq_one_of_closed_scalar_retract F G R hGF hclosed h₁ h₂ a hR

end QuantumCharacteristicIdentities
