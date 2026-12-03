module

public import QuantumCharacteristicIdentities.StandardMinorCorner
public import QuantumCharacteristicIdentities.StandardMinorGrading
public import QuantumCharacteristicIdentities.StandardPBWLeadingBasis

/-! # Length and terminal-block restrictions on characteristic coefficients -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

noncomputable section

open Module

variable {K : Type*} [Field K] [CharZero K]

/-- The lexicographically indexed basis has the same coordinates as the
standard ordered basis, after forgetting the order synonym on letters. -/
theorem lexOrderedBasis_repr_eq (q : Kˣ) (n : ℕ)
    (x : Reflection.Algebra (standardR (ι := Fin (n + 1)) (q : K)))
    (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1)))) :
    (lexOrderedBasis q).repr x w = (standardOrderedBasis q).coord (lexOrderedWordEquiv w) x := by
  rw [lexOrderedBasis, Basis.repr_reindex_apply, Basis.coord_apply, Equiv.symm_symm]

/-- In the lexicographically indexed basis, a minor of degree `j` has
coordinates only at words of length `j`. -/
theorem standardMinor_lexOrdered_repr_eq_zero_of_length_ne (q : Kˣ) (n j : ℕ)
    (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1)))) (hw : w.val.length ≠ j) :
    (lexOrderedBasis q).repr (universalStandardMinor (q : K) n j) w = 0 := by
  rw [lexOrderedBasis_repr_eq q n]
  exact standardMinor_orderedCoord_eq_zero_of_length_ne q n j (lexOrderedWordEquiv w)
    (by
      change (w.val.map ofLex).length ≠ j
      simpa only [List.length_map] using hw)

theorem standardMinor_lexOrdered_length_of_repr_ne_zero (q : Kˣ) (n j : ℕ)
    (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1))))
    (hw : (lexOrderedBasis q).repr (universalStandardMinor (q : K) n j) w ≠ 0) :
    w.val.length = j := by
  by_contra h
  exact hw (standardMinor_lexOrdered_repr_eq_zero_of_length_ne q n j w h)

/-- The degree `k + 1` coefficient has no PBW word supported entirely
in the terminal block of rank `k`. This version uses index inequalities
in the ambient matrix to specify terminal-block membership. -/
theorem standardMinor_lexOrdered_repr_eq_zero_of_terminal (q : Kˣ) (n k : ℕ)
    (hk : k ≤ n) (hd : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight (q : K) j ≠ 0)
    (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1))))
    (hterm : ∀ a ∈ w.val, n + 1 ≤ (ofLex a).1.val + k ∧ n + 1 ≤ (ofLex a).2.val + k) :
    (lexOrderedBasis q).repr (universalStandardMinor (q : K) n (k + 1)) w = 0 := by
  cases k with
  | zero =>
    apply standardMinor_lexOrdered_repr_eq_zero_of_length_ne
    have hnil : w.val = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      have := (hterm a ha).1
      have := (ofLex a).1.isLt
      omega
    simp [hnil]
  | succ k =>
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    rw [Nat.add_comm] at ha
    subst n
    have ha_pos : 0 < a := by omega
    rw [lexOrderedBasis_repr_eq q (a + k)]
    have hs : ∀ b ∈ (lexOrderedWordEquiv w).val, b ∈ Set.range (StandardCorner.tailPair a (k + 1)) := by
      intro b hb
      change b ∈ w.val.map ofLex at hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      obtain ⟨h₁,h₂⟩ := hterm c hc
      have hb₁ := (ofLex c).1.isLt
      have hb₂ := (ofLex c).2.isLt
      refine ⟨(⟨(ofLex c).1.val - a, by omega⟩, ⟨(ofLex c).2.val - a, by omega⟩), ?_⟩
      apply Prod.ext <;> apply Fin.ext <;>
        simp only [StandardCorner.tailPair, StandardCorner.tailEmbedding_val] <;> omega
    exact StandardCorner.specialize_succ_rank_minor_tailCoordinate_eq_zero q a k ha_pos hd hw
      (lexOrderedWordEquiv w) hs

end

end QuantumCharacteristicIdentities.StandardPBW
