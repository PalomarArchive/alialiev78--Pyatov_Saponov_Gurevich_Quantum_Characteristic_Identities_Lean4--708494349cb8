module

public import QuantumCharacteristicIdentities.Epsilon
public import QuantumCharacteristicIdentities.StandardR
public import Mathlib.Data.List.OfFn
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The quantum Levi-Civita tensor in finite tensor coordinates

Fixing the positions outside an adjacent pair makes the corresponding
two-leg slice a vector indexed by pairs of colors. On this slice the actual
standard braid matrix acts by matrix multiplication.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities

variable {ι K : Type*} [LinearOrder ι]

/-- A length-`n` list is represented as a function on tensor positions. -/
def wordToTensor {n : Nat} (word : List ι) (hlen : word.length = n) : Fin n → ι :=
  fun i => word.get (Fin.cast hlen.symm i)

omit [LinearOrder ι] in
@[simp] theorem ofFn_wordToTensor {n : Nat} (word : List ι) (hlen : word.length = n) :
    List.ofFn (wordToTensor word hlen) = word := by
  subst n
  change List.ofFn (List.get word) = word
  exact List.ofFn_get word

omit [LinearOrder ι] in
@[simp] theorem wordToTensor_ofFn {n : Nat} (word : Fin n → ι) :
    wordToTensor (List.ofFn word) List.length_ofFn = word := by
  apply List.ofFn_injective
  exact ofFn_wordToTensor (List.ofFn word) List.length_ofFn

/-- Coordinates of the quantum alternating tensor on the finite word space. -/
def tensorEpsilon [Ring K] (q : K) {n : Nat} (word : Fin n → ι) : K :=
  quantumEpsilon q (List.ofFn word)

variable [Field K]

@[simp] theorem tensorEpsilon_id (q : K) (n : Nat) :
    tensorEpsilon q (id : Fin n → Fin n) = 1 := by
  rw [tensorEpsilon, List.ofFn_id, quantumEpsilon_finRange]

omit [LinearOrder ι] in
theorem wordPair_length {n : Nat} {pre tail : List ι}
    (hlen : pre.length + tail.length + 2 = n) (a b : ι) :
    (pre ++ a :: b :: tail).length = n := by
  simpa only [List.length_append, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm] using hlen

/-- Hold the outside coordinates fixed and vary the ordered pair of colors. -/
def tensorPairSlice {n : Nat} (f : (Fin n → ι) → K) (pre tail : List ι)
    (hlen : pre.length + tail.length + 2 = n) : ι × ι → K :=
  fun ab => f (wordToTensor (pre ++ ab.1 :: ab.2 :: tail) (wordPair_length hlen _ _))

/-- Extend a fixed-degree coefficient function by zero to other lengths. -/
def tensorFunctionOnWords {n : Nat} (f : (Fin n → ι) → K) (word : List ι) : K :=
  if hlen : word.length = n then f (wordToTensor word hlen) else 0

omit [LinearOrder ι] in
@[simp] theorem tensorFunctionOnWords_ofFn {n : Nat} (f : (Fin n → ι) → K) (word : Fin n → ι) :
    tensorFunctionOnWords f (List.ofFn word) = f word := by
  simp [tensorFunctionOnWords]

section Matrix

variable [Fintype ι]

/-- Each adjacent pair acts by the standard braid matrix with sign eigenvalue. -/
def StandardTensorSignEigenvector (q : K) {n : Nat} (f : (Fin n → ι) → K) : Prop :=
  ∀ (pre tail : List ι) (hlen : pre.length + tail.length + 2 = n),
    (standardR q).mulVec (tensorPairSlice f pre tail hlen) =
      fun ab => (-q⁻¹) * tensorPairSlice f pre tail hlen ab

private theorem standardR_mulVec_tensorPairSlice {n : Nat} (q : K) (f : (Fin n → ι) → K)
    (pre tail : List ι) (hlen : pre.length + tail.length + 2 = n) (a b : ι) :
    (standardR q).mulVec (tensorPairSlice f pre tail hlen) (a, b) =
      standardPairAction q (tensorFunctionOnWords f) pre tail a b := by
  rw [standardR_mulVec_apply]
  simp [standardPairAction, tensorFunctionOnWords, tensorPairSlice, wordPair_length hlen]

theorem standardTensorSignEigenvector_iff_wordSignEigenvector (q : K)
    {n : Nat} (f : (Fin n → ι) → K) :
    StandardTensorSignEigenvector q f ↔ WordSignEigenvector q n (tensorFunctionOnWords f) := by
  constructor
  · intro h pre tail a b hab
    have hlen : pre.length + tail.length + 2 = n := by
      simpa only [List.length_append, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm] using hab
    have he := congrFun (h pre tail hlen) (a, b)
    rw [standardR_mulVec_tensorPairSlice] at he
    simpa [tensorFunctionOnWords, tensorPairSlice, hab] using he
  · intro h pre tail hlen
    funext ab
    rcases ab with ⟨a, b⟩
    rw [standardR_mulVec_tensorPairSlice]
    simpa [tensorFunctionOnWords, tensorPairSlice, wordPair_length hlen] using
      h pre tail a b (wordPair_length hlen a b)

/-- The concrete standard (R)-matrix satisfies the normalized sign equation
of Pyatov–Saponov (2.5) in each adjacent tensor position. -/
theorem tensorEpsilon_standardSignEigenvector {q : K} (hq : q ≠ 0) (n : Nat) :
    StandardTensorSignEigenvector q (tensorEpsilon (ι := ι) q (n := n)) := by
  rw [standardTensorSignEigenvector_iff_wordSignEigenvector]
  intro pre tail a b hab
  have hlen : pre.length + tail.length + 2 = n := by
    simpa only [List.length_append, List.length_cons, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using hab
  simpa [standardPairAction, tensorFunctionOnWords, tensorEpsilon, wordPair_length hlen]
    using quantumEpsilon_signEigenvector hq n pre tail a b hab

end Matrix

/-- The top standard sign eigenspace consists exactly of multiples of the
normalized quantum Levi-Civita tensor. -/
theorem standardTensor_top_sign_line {q : K} {n : Nat} {f : (Fin n → Fin n) → K}
    (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) (hf : StandardTensorSignEigenvector q f) :
    ∀ word, f word = tensorEpsilon q word * f id := by
  intro word
  have hsign := (standardTensorSignEigenvector_iff_wordSignEigenvector q f).mp hf
  have he := standard_top_sign_coordinate hq hdiag hsign (word := List.ofFn word)
      List.length_ofFn
  simpa [tensorEpsilon, ← List.ofFn_id] using he

/-- The next standard sign eigenspace is zero. -/
theorem standardTensor_next_sign_zero {q : K} {n : Nat} {f : (Fin (n + 1) → Fin n) → K}
    (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) (hf : StandardTensorSignEigenvector q f) :
    f = 0 := by
  funext word
  have hsign := (standardTensorSignEigenvector_iff_wordSignEigenvector q f).mp hf
  change f word = 0
  rw [← tensorFunctionOnWords_ofFn f word]
  exact standard_next_sign_coordinate_zero hq hdiag hsign List.length_ofFn

open Matrix

/-- The simultaneous sign eigenspace of the adjacent standard braid matrices. -/
def standardSignSpace [Fintype ι] (q : K) (n : Nat) : Submodule K ((Fin n → ι) → K) where
  carrier := { f | StandardTensorSignEigenvector q f }
  zero_mem' := by
    intro pre tail hlen
    change (standardR q).mulVec (0 : ι × ι → K) = fun _ => (-q⁻¹) * 0
    simp
    rfl
  add_mem' := by
    intro f g hf hg pre tail hlen
    have hadd : tensorPairSlice (f + g) pre tail hlen =
        tensorPairSlice f pre tail hlen + tensorPairSlice g pre tail hlen := rfl
    rw [hadd, mulVec_add, hf pre tail hlen, hg pre tail hlen]
    ext ab
    simp [mul_add]
  smul_mem' := by
    intro c f hf pre tail hlen
    have hsmul : tensorPairSlice (c • f) pre tail hlen = c • tensorPairSlice f pre tail hlen := rfl
    rw [hsmul, mulVec_smul, hf pre tail hlen]
    ext ab
    simp [smul_eq_mul, mul_left_comm]

/-- The increasing coordinate identifies the top sign eigenspace with its field. -/
def standardTopSignEquiv {q : K} {n : Nat} (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) :
    standardSignSpace (ι := Fin n) q n ≃ₗ[K] K where
  toFun f := f.1 id
  invFun c := c • ⟨tensorEpsilon q, tensorEpsilon_standardSignEigenvector hq n⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext word
    change (f.1 id) * tensorEpsilon q word = f.1 word
    rw [mul_comm, ← standardTensor_top_sign_line hq hdiag f.2]
  right_inv := by
    intro c
    change c * tensorEpsilon q (id : Fin n → Fin n) = c
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem standardTopSign_finrank {q : K} (n : Nat) (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) :
    Module.finrank K (standardSignSpace (ι := Fin n) q n) = 1 := by
  exact (standardTopSignEquiv (n := n) hq hdiag).finrank_eq.trans (CommSemiring.finrank_self K)

theorem standardNextSign_eq_bot {q : K} (n : Nat) (hq : q ≠ 0) (hdiag : q + q⁻¹ ≠ 0) :
    standardSignSpace (ι := Fin n) q (n + 1) = ⊥ := by
  ext f
  rw [Submodule.mem_bot]
  exact ⟨standardTensor_next_sign_zero hq hdiag, fun hf => hf.symm ▸ Submodule.zero_mem _⟩

end QuantumCharacteristicIdentities
