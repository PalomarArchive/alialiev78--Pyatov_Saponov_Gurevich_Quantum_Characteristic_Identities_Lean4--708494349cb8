module

public import QuantumCharacteristicIdentities.StandardPBWMonodromy
public import QuantumCharacteristicIdentities.StandardPBWLaurent
public import QuantumCharacteristicIdentities.StandardDeterminantLaurent
public import QuantumCharacteristicIdentities.EvenRankLocal
import Mathlib.RingTheory.Localization.FractionRing

/-! # Braid monodromy on Laurent tensor words -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Matrix
open scoped LaurentPolynomial

variable {K I : Type*} [CommRing K] [IsDomain K] [LinearOrder I] [Fintype I]

omit [IsDomain K] [Fintype I] in
theorem map_unitBraid {F : Type*} [CommRing F] (f : K →+* F) (q : Kˣ) :
    (unitBraid (I := I) q).map f = unitBraid (Units.map f.toMonoidHom q) := by
  ext a b
  simp only [unitBraid, Matrix.map_apply, Matrix.of_apply]
  unfold unitSwapWeight unitDiagWeight unitDelta
  split_ifs <;> simp [← map_inv]

omit [IsDomain K] [LinearOrder I] [Fintype I] in
private theorem map_tensor_injective (n : ℕ) :
    Function.Injective (fun M : Matrix (Fin n → I) (Fin n → I) K =>
      M.map (algebraMap K (FractionRing K))) := by
  intro A B h
  ext a b
  exact IsFractionRing.injective K (FractionRing K) (congrFun (congrFun h a) b)

private theorem map_tensorAdjacent (q : Kˣ) (n i : ℕ) :
    (tensorAdjacent (unitBraid (I := I) q) n i).map (algebraMap K (FractionRing K)) =
      tensorAdjacent
        (standardR ((Units.map (algebraMap K (FractionRing K)).toMonoidHom q : (FractionRing K)ˣ)
          : FractionRing K)) n i := by
  rw [tensorAdjacent_map_coeff (algebraMap K (FractionRing K)), map_unitBraid,
    unitBraid_eq_standardR]

/-- Over a domain, the standard unit braid satisfies the local Hecke equation on tensor words. -/
theorem unitTensorAdjacent_hecke (q : Kˣ) {n i : ℕ} (hi : i + 1 < n) :
    let r := tensorAdjacent (unitBraid (I := I) q) n i
    r * r = 1 + unitDelta q • r := by
  dsimp only
  apply map_tensor_injective n
  dsimp only
  let F := FractionRing K
  let qF := Units.map (algebraMap K F).toMonoidHom q
  have h := tensorAdjacent_quad (standardR (ι := I) (qF : F))
    ((qF : F) - (qF : F)⁻¹) (standardR_hecke _ qF.ne_zero) hi
  have hm (M : Matrix (Fin n → I) (Fin n → I) K) :
      (unitDelta q • M).map (algebraMap K F) = algebraMap K F (unitDelta q) • M.map (algebraMap K F) := by
    ext a b
    simp [Matrix.smul_apply, smul_eq_mul]
  have hδ : algebraMap K F (unitDelta q) = (qF : F) - (qF : F)⁻¹ := by
    rw [unitDelta, map_sub, ← Units.val_inv_eq_inv_val, ← map_inv]
    rfl
  rw [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), hm, hδ]
  simp only [F, map_tensorAdjacent]
  exact h

private theorem standard_trace_braid {F : Type*} [Field F] (q : F) (hq : q ≠ 0) :
    Trace.firstPair (standardR (ι := I) q) * Trace.lastPair (standardR q) *
        Trace.firstPair (standardR q) =
      Trace.lastPair (standardR q) * Trace.firstPair (standardR q) * Trace.lastPair (standardR q) := by
  have hf : Trace.firstPair (standardR (ι := I) q) = standardR12 q := by
    rw [standardR12_eq_kronecker]
    ext ⟨a,b,c⟩ ⟨i,j,k⟩
    by_cases h : c = k <;>
      simp [Trace.firstPair, Trace.liftFirst, Matrix.reindex_apply, Matrix.submatrix_apply, h]
  have hl : Trace.lastPair (standardR (ι := I) q) = standardR23 q := by
    rw [standardR23_eq_kronecker]
    ext ⟨a,b,c⟩ ⟨i,j,k⟩
    by_cases h : a = i <;> simp [Trace.lastPair, h]
  rw [hf, hl]
  exact standardR_yang_baxter q hq

/-- Over a domain, the standard unit braid satisfies the neighboring braid relation. -/
theorem unitTensorAdjacent_braid (q : Kˣ) {n i : ℕ} (hi : i + 2 < n) :
    let r := tensorAdjacent (unitBraid (I := I) q) n
    r i * r (i+1) * r i = r (i+1) * r i * r (i+1) := by
  dsimp only
  apply map_tensor_injective n
  dsimp only
  let F := FractionRing K
  let qF := Units.map (algebraMap K F).toMonoidHom q
  simpa only [Matrix.map_mul, map_tensorAdjacent] using
    (tensorAdjacent_braid (standardR (ι := I) (qF : F))
      (standard_trace_braid _ qF.ne_zero) hi)

/-- The standard unit braid matrices in distant positions commute. -/
theorem unitTensorAdjacent_distant (q : Kˣ) {n i j : ℕ}
    (hij : i + 1 < j) (hj : j + 1 < n) :
    let r := tensorAdjacent (unitBraid (I := I) q) n
    Commute (r i) (r j) := by
  dsimp only
  apply show _ = _ from ?_
  apply map_tensor_injective n
  dsimp only
  let F := FractionRing K
  let qF := Units.map (algebraMap K F).toMonoidHom q
  simpa only [Matrix.map_mul, map_tensorAdjacent] using
    (tensorAdjacent_distant (standardR (ι := I) (qF : F)) hij hj).eq

variable {F : Type*} [Field F]

/-- Use the adjacent tensor generators from right to left. The last two
positions are reserved for the auxiliary slots. -/
noncomputable def laurentReverseTensorBraid (n i : ℕ) :
    Matrix (Fin (n+2) → I) (Fin (n+2) → I) F[T;T⁻¹] :=
  tensorAdjacent (standardLaurentBraid (K := F)) (n + 2) (n - i)

/-- The Laurent monodromy solves the reflection equation on the last two tensor slots. -/
theorem laurentTensorMonodromy_reflection (n : ℕ) :
    let r := laurentReverseTensorBraid (I := I) (F := F) n
    let L := braidMonodromy r 1 n
    r 0 * L * r 0 * L = L * r 0 * L * r 0 := by
  intro r L
  apply braidMonodromy_reflection r 0 n
  · intro i _ hi
    have he : n - (i + 1) + 1 = n - i := by omega
    have h := (unitTensorAdjacent_braid (I := I) (laurentParameter (K := F))
      (n := n + 2) (i := n - (i + 1)) (by omega)).symm
    simpa only [he, r, laurentReverseTensorBraid, laurentBraid_eq_unitBraid] using h
  · intro i j _ hij hj
    exact (by
      rw [show r i = tensorAdjacent (unitBraid (I := I) (laurentParameter (K := F)))
        (n+2) (n-i) by simp [r, laurentReverseTensorBraid, laurentBraid_eq_unitBraid]]
      rw [show r j = tensorAdjacent (unitBraid (I := I) (laurentParameter (K := F)))
        (n+2) (n-j) by simp [r, laurentReverseTensorBraid, laurentBraid_eq_unitBraid]]
      exact (unitTensorAdjacent_distant (I := I) (laurentParameter (K := F))
        (n := n + 2) (i := n - j) (j := n - i) (by omega) (by omega)).symm)

/-- Exact Laurent difference between the tensor monodromy and the identity. -/
theorem laurentTensorMonodromy_eq_one_add_correction (n : ℕ) :
    let r := laurentReverseTensorBraid (I := I) (F := F) n
    braidMonodromy r 1 n =
      1 + ((LaurentPolynomial.T 1 : F[T;T⁻¹]) - LaurentPolynomial.T (-1)) • braidMonodromyCorrection r 1 n := by
  intro r
  apply braidMonodromy_eq_one_add_correction
  intro i _ _
  exact (by
    change tensorAdjacent (standardLaurentBraid (K := F)) _ _ *
        tensorAdjacent (standardLaurentBraid (K := F)) _ _ =
      1 + ((LaurentPolynomial.T 1 : F[T;T⁻¹]) - LaurentPolynomial.T (-1)) •
        tensorAdjacent (standardLaurentBraid (K := F)) _ _
    rw [laurentBraid_eq_unitBraid]
    exact unitTensorAdjacent_hecke (I := I) (laurentParameter (K := F))
      (n := n + 2) (i := n - i) (by omega))

end QuantumCharacteristicIdentities.StandardPBW
