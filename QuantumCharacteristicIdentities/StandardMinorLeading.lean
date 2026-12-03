module

public import QuantumCharacteristicIdentities.StandardPBWCenterCount
public import QuantumCharacteristicIdentities.StandardPBWStrips
public import QuantumCharacteristicIdentities.StandardCenterLeadingReduction
public import QuantumCharacteristicIdentities.StandardMinorLeadingSupport

/-! # The pure leading term of a homogeneous central coefficient -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open PBWLeading

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- For a homogeneous central element of degree `k + 1`, vanishing of all
coordinates supported in the terminal block of rank `k` forces its leading
word to be the antidiagonal of the terminal block of rank `k + 1`. -/
theorem hasPureLeading_antidiagonal_of_support (q : Kˣ)
    (hq : ∀ m : ℤ, q ^ m = 1 → m = 0)
    (k : Fin (n + 1)) (z : Reflection.Algebra (standardR (ι := Fin (n + 1)) (q : K)))
    (hz : z ≠ 0) (hc : z ∈ Subalgebra.center K _)
    (hlen : ∀ w, (lexOrderedBasis q).repr z w ≠ 0 → w.val.length = k.val + 1)
    (hout : ∀ w, (lexOrderedBasis q).repr z w ≠ 0 →
      ∃ a b : Fin (n + 1), toLex (a, b) ∈ w.val ∧
        (a.val + k.val ≤ n ∨ b.val + k.val ≤ n)) :
    HasPureLeading (lexOrderedBasis q)
      (fun w => wordWeight (fun a => entryWeight (ofLex a)) w.val) z (pbwAntidiagonalWord k) := by
  let L := Reflection.generators (standardR (ι := Fin (n + 1)) (q : K))
  let Φ := lexOrderedBasis (I := Fin (n + 1)) q
  let wt (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1)))) :=
    wordWeight (fun a => entryWeight (ofLex a)) w.val
  have hS := standard_filteredSwap q L (Reflection.generators_satisfy _)
  have htop (w) (hw : Φ.repr z w ≠ 0) (hm : wt w = basisWeight Φ wt z) :
      w = pbwAntidiagonalWord k := by
    have hM : ∀ a, wordExponent (fun x y => weightedSkewExponent (ofLex y) (ofLex x)) a w.val = 0 := by
      intro a
      exact central_top_word_radical hS Φ (lexOrderedBasis_apply q) hq
        (fun a => Subalgebra.mem_center_iff.mp hc (lexGenerator q a)) w hw
        (fun v hv => (weight_le_basisWeight Φ wt hv).trans_eq hm.symm) a
    exact pbwWordExponent_radical_eq_antidiagonal_of_outside w hM k (hlen w hw) (hout w hw)
  obtain ⟨w, hw, hwm⟩ := exists_top_basis_index Φ wt hz
  obtain rfl := htop w hw hwm
  refine ⟨hw, ?_⟩
  intro v hv hne
  by_contra! hvc
  exact hne (htop v hvc (le_antisymm (weight_le_basisWeight Φ wt hvc) (hwm.symm ▸ hv)))


/-- The characteristic coefficient of degree `k + 1` has exactly the
antidiagonal of the terminal block of rank `k + 1` in its highest weight. -/
theorem standardMinor_pureLeading (q : Kˣ)
    (hq : ∀ m : ℤ, q ^ m = 1 → m = 0)
    (hd : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight (q : K) j ≠ 0) (k : Fin (n + 1)) :
    HasPureLeading (lexOrderedBasis q)
      (fun w => wordWeight (fun a => entryWeight (ofLex a)) w.val)
      (universalStandardMinor (q : K) n (k.val + 1)) (pbwAntidiagonalWord k) := by
  apply hasPureLeading_antidiagonal_of_support q hq k
  · exact universalStandardMinor_ne_zero_of_pos_le q.ne_zero n hd hw (by omega) (by omega)
  · exact standardMinors1995_mem_center q.ne_zero n hd hw (by omega)
  · exact standardMinor_lexOrdered_length_of_repr_ne_zero q n (k.val + 1)
  · intro w h
    by_contra h'
    push Not at h'
    apply h
    apply standardMinor_lexOrdered_repr_eq_zero_of_terminal q n k.val (by omega) hd hw w
    intro a ha
    have he := h' (ofLex a).1 (ofLex a).2 (by simpa only [Prod.mk.eta, toLex_ofLex] using ha)
    obtain ⟨ha', hb'⟩ := he
    exact ⟨by omega, by omega⟩

end QuantumCharacteristicIdentities.StandardPBW
