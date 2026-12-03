module

public import QuantumCharacteristicIdentities.StandardClosed
public import QuantumCharacteristicIdentities.EpsilonOverlap
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp

/-!
# Right inverse-contraction trace of the standard braiding

Order reversal changes the partial transpose to its transpose. The right
inverse contraction therefore has the reversed diagonal of the left one.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped BigOperators

variable {K : Type*} [Field K] {N : ℕ}

private def pairRev : (Fin N × Fin N) ≃ (Fin N × Fin N) :=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

private theorem pairRev_transpose (q : K) :
    Matrix.reindexRingEquiv (R := K) (pairRev (N := N)) (standardRPartialTranspose q)ᵀ =
      standardRPartialTranspose q := by
  ext ⟨x, y⟩ ⟨z, w⟩
  change standardRPartialTranspose q (z.rev, w.rev) (x.rev, y.rev) =
    standardRPartialTranspose q (x, y) (z, w)
  simp only [standardRPartialTranspose_apply, Prod.mk.injEq, Fin.rev_inj, Fin.rev_lt_rev]
  by_cases hxz : x = z
  · subst z
    by_cases hyw : y = w
    · subst w
      simp
    · simp [hyw, Ne.symm hyw, and_comm]
  · simp [hxz, Ne.symm hxz, and_left_comm]

/-- For the inverse partial transpose in (2.8) of Gurevich–Pyatov–Saponov
(1997), the contraction (2.10) gives the reversed diagonal of (2.9). -/
theorem standardR_right_weight_of_inverse (q : K) (hq : q ≠ 0)
    (inv : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (h : inv * standardRPartialTranspose q = 1) :
    (fun a b => ∑ c, inv (c, c) (a, b)) =
      Matrix.diagonal (fun i => standardCEntry q i.rev) := by
  let r := Matrix.reindexRingEquiv (R := K) (pairRev (N := N))
  have hrev : r (standardRPartialTranspose q)ᵀ = standardRPartialTranspose q :=
    pairRev_transpose q
  have hright : standardRPartialTranspose q * inv = 1 := mul_eq_one_comm.mp h
  have htrans : r (invᵀ) * standardRPartialTranspose q = 1 := by
    rw [← hrev, ← map_mul, ← transpose_mul, hright, transpose_one, map_one]
  have hweight := standardR_weight_of_inverse_eq q (standardCEntry q) _ htrans
    (standardCEntry_balance q hq)
  ext a b
  have hentry := congrFun (congrFun hweight b.rev) a.rev
  change (∑ c : Fin N, inv (c.rev, c.rev) (a.rev.rev, b.rev.rev)) = _ at hentry
  simp only [Fin.rev_rev] at hentry
  have hsum := Equiv.sum_comp (Fin.revPerm : Fin N ≃ Fin N) (fun c => inv (c, c) (a, b))
  change (∑ c : Fin N, inv (c.rev, c.rev) (a, b)) = _ at hsum
  rw [hsum] at hentry
  by_cases hab : a = b
  · subst b
    simpa using hentry
  · simpa [Matrix.diagonal_apply, hab, Ne.symm hab] using hentry

/-- The right weight from the inverse partial transpose is the last-leg
contraction of the top sign projector with the scalar in (2.21). -/
theorem standardR_right_weight_of_inverse_eq_scaled_lastEpsilonWeight (q : K) (hq : q ≠ 0)
    (n : ℕ) (hquantum : ∀ i ≤ n, qInteger q (i + 1) ≠ 0)
    (inv : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) K)
    (h : inv * standardRPartialTranspose q = 1) :
    (fun a b => ∑ c, inv (c, c) (a, b)) =
      (qInteger q (n + 1) / q ^ (n + 1)) • standardLastEpsilonWeight q n := by
  have hscalar : (qInteger q (n + 1) / q ^ (n + 1)) * (qInteger q (n + 1))⁻¹ =
      (q ^ (n + 1))⁻¹ := by
    field_simp [hq, hquantum n le_rfl]
  rw [standardR_right_weight_of_inverse q hq inv h,
    standardLastEpsilonWeight_eq q hq n hquantum, smul_smul, hscalar]
  ext a b
  simp [Matrix.diagonal_apply, smul_eq_mul, standardCEntry_eq_mul_DEntry q hq, mul_ite]

end QuantumCharacteristicIdentities
