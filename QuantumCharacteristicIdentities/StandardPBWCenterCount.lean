module

public import QuantumCharacteristicIdentities.StandardPBWCenterLattice
public import QuantumCharacteristicIdentities.StandardPBWDomain
public import QuantumCharacteristicIdentities.StandardPBWStrips

/-! # Entry multiplicities in leading words -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped BigOperators

/-- Entry multiplicities of a PBW word indexed by lexicographically ordered pairs. -/
def pbwWordExponentMatrix {n : ℕ} (w : List (Lex (Fin n × Fin n))) (a c : Fin n) : ℕ :=
  (w : Multiset (Lex (Fin n × Fin n))).count (toLex (a, c))

private theorem sum_map_eq_sum_count {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℤ) (w : List α) :
    (w.map f).sum = ∑ a, ((w : Multiset α).count a : ℤ) * f a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    have hb : ((b :: w : List α) : Multiset α) = b ::ₘ (w : Multiset α) := rfl
    simp only [List.map_cons, List.sum_cons, ih, hb, Multiset.count_cons, Nat.cast_add,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact add_comm ..

/-- Match the sign convention for exchanging a word with a generator to the
skew form on its matrix of entry multiplicities. -/
theorem pbwWordExponent_eq_neg_skewPairing {n : ℕ} (w : List (Lex (Fin n × Fin n)))
    (a : Lex (Fin n × Fin n)) :
    PBWLeading.wordExponent (fun x y => weightedSkewExponent (ofLex y) (ofLex x)) a w =
      -pbwSkewPairing (fun i j => (pbwWordExponentMatrix w i j : ℤ))
        (ofLex a).1 (ofLex a).2 := by
  rw [PBWLeading.wordExponent, sum_map_eq_sum_count, pbwSkewPairing, ← Finset.sum_neg_distrib]
  apply (Fintype.sum_equiv (toLex : (Fin n × Fin n) ≃ _) _ _ ?_).symm
  intro p
  simp only [Prod.mk.eta, pbwWordExponentMatrix, ofLex_toLex,
    weightedSkewExponent_swap (ofLex a) p, mul_neg, mul_comm]

/-- Vanishing leading commutation exponents imply the radical conditions
on entry multiplicities. -/
theorem pbwWordExponentMatrix_radical {n : ℕ} (w : List (Lex (Fin n × Fin n)))
    (h : ∀ a, PBWLeading.wordExponent (fun x y => weightedSkewExponent (ofLex y) (ofLex x)) a w = 0) :
    ∀ i j, pbwSkewPairing (fun a c => (pbwWordExponentMatrix w a c : ℤ)) i j = 0 := by
  intro i j
  have he := (pbwWordExponent_eq_neg_skewPairing w (toLex (i, j))).symm.trans (h (toLex (i, j)))
  simpa only [ofLex_toLex, neg_eq_zero] using he

/-- The sum of the entry counts is the word length. -/
theorem pbwWordExponentMatrix_degree {n : ℕ} (w : List (Lex (Fin n × Fin n))) :
    (∑ i, ∑ j, pbwWordExponentMatrix w i j) = w.length := by
  calc
    _ = ∑ p : Fin n × Fin n, pbwWordExponentMatrix w p.1 p.2 :=
      (Fintype.sum_prod_type (fun p : Fin n × Fin n => pbwWordExponentMatrix w p.1 p.2)).symm
    _ = ∑ b, (w : Multiset (Lex (Fin n × Fin n))).count b := Fintype.sum_equiv (toLex : (Fin n × Fin n) ≃ _) _ _
      (fun ⟨_, _⟩ => rfl)
    _ = w.length := by
      have h : (w.length : ℤ) = ∑ b, ((w : Multiset (Lex (Fin n × Fin n))).count b : ℤ) := by
        simpa using sum_map_eq_sum_count (fun (_ : Lex (Fin n × Fin n)) => (1 : ℤ)) w
      exact_mod_cast h.symm

/-- An ordered word is determined by its matrix of multiplicities. -/
theorem pbwWordExponentMatrix_injective {n : ℕ} :
    Function.Injective (fun w : PBWLeading.OrderedWord (Lex (Fin n × Fin n)) =>
      pbwWordExponentMatrix w.val) := by
  intro w v he
  apply PBWLeading.wordMultiplicity_injective
  ext a
  have h := congrFun (congrFun he (ofLex a).1) (ofLex a).2
  simp only [PBWLeading.wordMultiplicity, Multiset.toFinsupp_apply]
  simpa only [pbwWordExponentMatrix, Prod.mk.eta, toLex_ofLex] using h


/-- The multiplicity is also the usual element count in the underlying list. -/
theorem pbwWordExponentMatrix_eq_list_count {n : ℕ} (w : List (Lex (Fin n × Fin n))) (a c : Fin n) :
    pbwWordExponentMatrix w a c = w.count (toLex (a, c)) := by
  induction w with
  | nil => simp [pbwWordExponentMatrix]
  | cons b w ih =>
    by_cases h : b = toLex (a, c)
    · subst b
      rw [List.count_cons_self, ← ih]
      unfold pbwWordExponentMatrix
      exact Multiset.count_cons_self (toLex (a, c)) (w : Multiset (Lex (Fin n × Fin n)))
    · rw [List.count_cons_of_ne h, ← ih]
      unfold pbwWordExponentMatrix
      exact Multiset.count_cons_of_ne (fun e => h e.symm) (w : Multiset (Lex (Fin n × Fin n)))

/-- The only radical word of length `k + 1` meeting the complement of the
trailing block of size `k` is the next antidiagonal word. -/
theorem pbwWordExponent_radical_eq_antidiagonal_of_outside {n : ℕ}
    (w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1))))
    (h : ∀ a, PBWLeading.wordExponent (fun x y => weightedSkewExponent (ofLex y) (ofLex x)) a w.val = 0)
    (k : Fin (n + 1)) (hdeg : w.val.length = k.val + 1)
    (hout : ∃ a b, toLex (a,b) ∈ w.val ∧ (a.val + k.val ≤ n ∨ b.val + k.val ≤ n)) :
    w = pbwAntidiagonalWord k := by
  apply pbwOrderedWord_eq_antidiagonal_of_outside_trailing w _ k hdeg hout
  simpa only [pbwWordExponentMatrix_eq_list_count] using pbwWordExponentMatrix_radical w.val h

/-- Radical ordered words of degree `d`. -/
def PBWRadicalOrderedWords (n d : ℕ) :=
  {w : PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1))) //
    (∀ a, PBWLeading.wordExponent (fun x y => weightedSkewExponent (ofLex y) (ofLex x)) a w.val = 0) ∧
    w.val.length = d}

/-- A radical word is determined by its trailing antidiagonal multiplicities. -/
def pbwRadicalOrderedWordsEmbed (n d : ℕ) :
    PBWRadicalOrderedWords n d ↪ PBWStripDegrees n d where
  toFun w :=
    pbwRadicalGradedEquiv d ⟨pbwWordExponentMatrix w.val.val,
      pbwWordExponentMatrix_radical w.val.val w.property.1,
      (pbwWordExponentMatrix_degree w.val.val).trans w.property.2⟩
  inj' := by
    intro w v h
    apply Subtype.ext
    apply pbwWordExponentMatrix_injective
    exact congrArg Subtype.val ((pbwRadicalGradedEquiv d).injective h)

instance (n d : ℕ) : Finite (PBWRadicalOrderedWords n d) :=
  Finite.of_injective (pbwRadicalOrderedWordsEmbed n d) (pbwRadicalOrderedWordsEmbed n d).injective

end QuantumCharacteristicIdentities.StandardPBW
