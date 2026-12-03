module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The standard braid matrix of `GL_q(N)`

The basis is ordered increasingly. On two different letters the standard braid
matrix exchanges them and adds a diagonal term on the increasing pair. This
is the convention for which the quantum trace in Pyatov–Saponov (1995), (2.4),
has increasing diagonal weights.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

open Matrix
open scoped Kronecker

variable {K ι : Type*} [Field K] [LinearOrder ι]

namespace StandardBraid

/-- A matrix with at most two contributions to each column. -/
def sparseMatrix {α : Type*} [DecidableEq α]
    (swap : α → α) (weight diag : α → K) : Matrix α α K :=
  Matrix.of fun i j => (if i = swap j then weight j else 0) + (if i = j then diag j else 0)

theorem sparse_mul_right {α : Type*} [DecidableEq α] [Fintype α]
    (M : Matrix α α K) (swap : α → α) (weight diag : α → K) (i j : α) :
    (M * sparseMatrix swap weight diag) i j = M i (swap j) * weight j + M i j * diag j := by
  simp [Matrix.mul_apply, sparseMatrix, mul_add, Finset.sum_add_distrib, mul_ite]

def swapWeight (q : K) (a b : ι) : K := if a = b then q else 1

def diagWeight (q : K) (a b : ι) : K := if a < b then q - q⁻¹ else 0

end StandardBraid

open StandardBraid

/-- Standard braid matrix on `V ⊗ V`, indexed by pairs of basis labels. -/
def standardR (q : K) : Matrix (ι × ι) (ι × ι) K :=
  sparseMatrix Prod.swap (fun j => swapWeight q j.1 j.2) (fun j => diagWeight q j.1 j.2)

theorem standardR_apply (q : K) (i j : ι × ι) :
    standardR q i j =
      (if i = (j.2, j.1) then (if j.1 = j.2 then q else 1) else 0) +
      (if i = j then (if j.1 < j.2 then q - q⁻¹ else 0) else 0) := rfl

theorem standardR_mul_apply [Fintype ι] (q : K) (M : Matrix (ι × ι) (ι × ι) K)
    (i j : ι × ι) :
    (M * standardR (ι := ι) q) i j =
      M i (j.2, j.1) * (if j.1 = j.2 then q else 1) +
      M i j * (if j.1 < j.2 then q - q⁻¹ else 0) := by
  exact sparse_mul_right _ _ _ _ _ _

theorem standardR_mulVec_apply [Fintype ι] (q : K) (f : ι × ι → K) (a b : ι) :
    (standardR q *ᵥ f) (a, b) =
      if a = b then q * f (a, b)
      else if a < b then f (b, a) + (q - q⁻¹) * f (a, b) else f (b, a) := by
  have hs (j : ι × ι) : (a, b) = (j.2, j.1) ↔ j = (b, a) := by
    rcases j with ⟨x, y⟩
    simp [Prod.mk.injEq, eq_comm, and_comm]
  simp only [Matrix.mulVec, dotProduct, standardR_apply, hs, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : a = b
  · subst b
    simp
  · by_cases hab : a < b <;> simp [h, Ne.symm h, hab]

private theorem q_sq (q : K) (hq : q ≠ 0) : q * q = 1 + (q - q⁻¹) * q := by
  rw [sub_mul, inv_mul_cancel₀ hq]
  ring

/-- The Hecke quadratic equation (2.3) in Pyatov–Saponov (1995). -/
theorem standardR_hecke [Fintype ι] (q : K) (hq : q ≠ 0) :
    standardR (ι := ι) q * standardR q = 1 + (q - q⁻¹) • standardR q := by
  ext i ⟨a, b⟩
  rw [standardR_mul_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [standardR_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Ne.symm (ne_of_lt hab), ne_of_lt hab, hab, not_lt_of_gt hab, ite_false, ite_true,
      mul_one, Matrix.one_apply]
    by_cases h : i = (a, b) <;> (simp [h]; try ring)
  · simp only [standardR_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      lt_irrefl, ite_false, ite_true, mul_zero, add_zero, Matrix.one_apply]
    by_cases h : i = (a, a) <;> simp [h, q_sq q hq]
  · simp only [standardR_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Ne.symm (ne_of_lt hba), ne_of_lt hba, hba, not_lt_of_gt hba, ite_false, ite_true,
      mul_one, mul_zero, add_zero, Matrix.one_apply]
    by_cases h : i = (a, b) <;> simp [h]

/-- `R ⊗ 1` acting on the first two positions of a right-associated triple. -/
def standardR12 (q : K) : Matrix (ι × ι × ι) (ι × ι × ι) K :=
  sparseMatrix (fun j => (j.2.1, j.1, j.2.2)) (fun j => swapWeight q j.1 j.2.1)
    (fun j => diagWeight q j.1 j.2.1)

/-- `1 ⊗ R` acting on the last two positions of a right-associated triple. -/
def standardR23 (q : K) : Matrix (ι × ι × ι) (ι × ι × ι) K :=
  sparseMatrix (fun j => (j.1, j.2.2, j.2.1)) (fun j => swapWeight q j.2.1 j.2.2)
    (fun j => diagWeight q j.2.1 j.2.2)

theorem standardR12_eq_kronecker (q : K) :
    (standardR12 q : Matrix (ι × ι × ι) (ι × ι × ι) K) =
      Matrix.reindex (Equiv.prodAssoc ι ι ι) (Equiv.prodAssoc ι ι ι)
        (standardR q ⊗ₖ (1 : Matrix ι ι K)) := by
  ext ⟨a, b, c⟩ ⟨x, y, z⟩
  change standardR12 q (a, b, c) (x, y, z) = standardR q (a, b) (x, y) * (1 : Matrix ι ι K) c z
  by_cases h : c = z <;>
    simp [standardR12, sparseMatrix, standardR_apply, swapWeight, diagWeight, Prod.mk.injEq, h, Matrix.one_apply]

theorem standardR23_eq_kronecker (q : K) :
    (standardR23 q : Matrix (ι × ι × ι) (ι × ι × ι) K) = (1 : Matrix ι ι K) ⊗ₖ standardR q := by
  ext ⟨a, b, c⟩ ⟨x, y, z⟩
  simp only [standardR23, sparseMatrix, Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply]
  rw [standardR_apply]
  by_cases h : a = x <;> simp [swapWeight, diagWeight, Prod.mk.injEq, h]

private theorem ite_q (q : K) (p : Prop) [Decidable p] :
    (if p then q else 0) = (if p then 1 else 0) * q := by
  split <;> simp

private theorem ite_delta (q : K) (p : Prop) [Decidable p] :
    (if p then q - q⁻¹ else 0) = (if p then 1 else 0) * (q - q⁻¹) := by
  exact ite_q (q - q⁻¹) p

private theorem ite_qsq_sub_one (q : K) (p : Prop) [Decidable p] :
    (if p then -1 + q ^ 2 else 0) = (if p then 1 else 0) * (-1 + q ^ 2) :=
  ite_q (-1 + q ^ 2) p

set_option maxHeartbeats 1200000 in
/-- The braid form of the Yang–Baxter equation, (2.2) in Pyatov–Saponov (1995). -/
theorem standardR_yang_baxter [Fintype ι] (q : K) (hq : q ≠ 0) :
    (standardR12 q : Matrix (ι × ι × ι) (ι × ι × ι) K) * standardR23 q * standardR12 q =
      standardR23 q * standardR12 q * standardR23 q := by
  ext i ⟨a, b, c⟩
  simp only [standardR12, standardR23]
  simp only [sparse_mul_right]
  simp only [sparseMatrix, swapWeight, diagWeight]
  rcases lt_trichotomy a b with hab | hab | hba <;>
    rcases lt_trichotomy b c with hbc | hbc | hcb <;>
    rcases lt_trichotomy a c with hac | hac | hca <;>
    subst_vars <;>
    simp_all [not_lt_of_gt, ne_of_lt, ne_of_gt]
  all_goals
    first
    | exact False.elim (lt_asymm (hab.trans hbc) hca)
    | exact False.elim (lt_asymm (hcb.trans hba) hac)
    | (simp only [ite_q q, ite_delta q]; field_simp [hq]; ring_nf)
  all_goals (simp only [ite_qsq_sub_one q]; ring)

end QuantumCharacteristicIdentities
