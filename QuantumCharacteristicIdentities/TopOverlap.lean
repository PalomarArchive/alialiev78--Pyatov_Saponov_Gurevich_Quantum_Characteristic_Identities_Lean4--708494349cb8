module

public import QuantumCharacteristicIdentities.Antisymmetrizer
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Overlap of adjacent top antisymmetrizers

The vanishing of the next projector implies a nonzero scalar for the
threefold product of the two shifted top projectors. Contracting this
product gives an inverse for the overlap of the two top tensors.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Hecke

open scoped BigOperators

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem geometric_succ_left (z : K) (k : ℕ) :
    geometric z (k + 1) = z * geometric z k + 1 := by
  rw [geometric, Finset.sum_range_succ', geometric, Finset.mul_sum]
  simp only [pow_succ', pow_zero]

/-- With the next antisymmetrizer zero, compression of the shifted top
projector across the unshifted one is a scalar multiple of the latter. -/
theorem System.top_overlap {z : K} {k : ℕ} (s : System K A z (k + 1))
    (hn : ∀ j < k + 2, geometric z (j + 1) ≠ 0)
    (hnext : antisymmetrizer s.T z (k + 2) = 0) :
    let P := antisymmetrizer s.T z (k + 1)
    let Q := antisymmetrizer (s.shift 1).T z (k + 1)
    ((geometric z (k + 1)) ^ 2) • (P * Q * P) = z ^ k • P := by
  let P := antisymmetrizer s.T z (k + 1)
  let t := (s.shift 1).T
  let Q := antisymmetrizer t z (k + 1)
  let M := antisymmetrizer t z k
  let G := geometric z (k + 1)
  let H := geometric z k
  have hP : P * P = P := s.idempotent (by omega) (fun j hj => hn j (by omega))
  have hMP : M * P = P := (s.absorb_block (m := k) (a := 1) (n := k + 1) (by omega)
    (fun j hj => hn j (by omega)) (fun j hj => hn j (by omega)) (by omega)).1
  have hstep : G • Q = shuffle t z k * M := by
    dsimp only [G, Q, M]
    rw [antisymmetrizer_step, smul_smul, mul_inv_cancel₀ (hn k (by omega)), one_smul]
  have hcompress : P * (shuffle t z k * P) = H • (P * s.T k * P) + z ^ k • P := by
    rw [shuffle, Finset.sum_range_succ, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, chain_self]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, hP]
    congr 1
    dsimp only [H]
    rw [geometric, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' := Finset.mem_range.mp ha
    have hd : P * chain t a (k - 1) = P :=
      mul_word_of_eigen t (fun i hai hik =>
        s.right_eigen (n := k + 1) (i := 1 + i) (by omega)
          (fun j hj => hn j (by omega)) (by omega))
    rw [chain_step_right t ha', ← mul_assoc, ← mul_assoc, hd]
    change z ^ a • (P * s.T (1 + (k - 1)) * P) = _
    rw [show 1 + (k - 1) = k by omega]
  have hshift : G • (P * Q * P) = H • (P * s.T k * P) + z ^ k • P := by
    calc
      _ = P * (G • Q) * P := by rw [mul_smul_comm, smul_mul_assoc]
      _ = P * (shuffle t z k * P) := by
        rw [hstep, mul_assoc, mul_assoc (shuffle t z k), hMP]
      _ = _ := hcompress
  have hlast := s.compression (n := k + 1) le_rfl hn
  change _ = z ^ (k + 1) • P + G • (P * s.T ((k + 1) - 1) * P) at hlast
  rw [hnext, smul_zero, Nat.add_sub_cancel] at hlast
  have hz : G • (P * s.T k * P) = -(z ^ (k + 1) • P) :=
    eq_neg_of_add_eq_zero_right hlast.symm
  change G ^ 2 • (P * Q * P) = z ^ k • P
  rw [pow_two, ← smul_smul, hshift, smul_add, smul_comm G H, hz, smul_neg, smul_smul, smul_smul,
    add_comm, ← sub_eq_add_neg, show H * z ^ (k + 1) = z ^ k * (z * H) by
      rw [pow_succ]; ac_rfl, mul_comm G (z ^ k), ← sub_smul, ← mul_sub,
    show G - z * H = 1 by
      dsimp only [G, H]
      rw [geometric_succ_left, add_comm, add_sub_cancel_right], mul_one]

section Rectangular

variable {I D : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
/-- The overlap v₂u₁ is invertible whenever the top projectors have
normalized rectangular factorizations and their threefold product has
nonzero scalar compression. -/
theorem isUnit_overlap_of_top_overlap (F₁ F₂ : Matrix D I K) (G₁ G₂ : Matrix I D K)
    (h₁ : G₁ * F₁ = 1) (a b : K) (hb : b ≠ 0)
    (h : a • ((F₁ * G₁) * (F₂ * G₂) * (F₁ * G₁)) = b • (F₁ * G₁)) :
    IsUnit (G₂ * F₁ : Matrix I I K) := by
  have he := congrArg (fun P : Matrix D D K => (G₁ * P * F₁ : Matrix I I K)) h
  have hform : a • ((G₁ * F₂) * (G₂ * F₁) : Matrix I I K) = b • (1 : Matrix I I K) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G₁ F₁,
      h₁, Matrix.one_mul, Matrix.mul_one] using he
  refine isUnit_iff_exists_inv'.mpr ⟨(b⁻¹ * a) • (G₁ * F₂), ?_⟩
  rw [Matrix.smul_mul, ← smul_smul, hform, smul_smul, inv_mul_cancel₀ hb, one_smul]

/-- The overlap at the end of the characteristic-word argument is a unit
under the rank and nonvanishing conditions of the paper. -/
theorem System.isUnit_top_overlap {z : K} {k : ℕ} (s : System K (Matrix D D K) z (k + 1))
    (hz : z ≠ 0) (hn : ∀ j < k + 2, geometric z (j + 1) ≠ 0)
    (hnext : antisymmetrizer s.T z (k + 2) = 0)
    (F₁ F₂ : Matrix D I K) (G₁ G₂ : Matrix I D K)
    (h₁ : G₁ * F₁ = 1)
    (hP : antisymmetrizer s.T z (k + 1) = F₁ * G₁)
    (hQ : antisymmetrizer (s.shift 1).T z (k + 1) = F₂ * G₂) :
    IsUnit (G₂ * F₁ : Matrix I I K) := by
  apply isUnit_overlap_of_top_overlap F₁ F₂ G₁ G₂ h₁ (geometric z (k + 1) ^ 2) (z ^ k) (pow_ne_zero _ hz)
  simpa only [hP, hQ] using s.top_overlap hn hnext

end Rectangular

end QuantumCharacteristicIdentities.Hecke
