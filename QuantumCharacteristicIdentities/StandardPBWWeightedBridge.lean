module

public import QuantumCharacteristicIdentities.StandardPBWWeighted
public import QuantumCharacteristicIdentities.StandardPBWLeading

/-! # The standard reflection equations in the weighted word filtration -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

variable {N : ℕ}

variable {F B : Type*} [Field F] [Ring B] [Algebra F B]

/-- The standard reflection algebra satisfies the filtered commutation
hypothesis used to control leading terms of arbitrary words. -/
theorem standard_filteredSwap (q : Fˣ) (L : Matrix (Fin N) (Fin N) B)
    (hL : Reflection.Satisfies (standardR (q : F)) L) :
    PBWLeading.FilteredSwap
      (fun a : Lex (Fin N × Fin N) => L (ofLex a).1 (ofLex a).2)
      (fun a => entryWeight (ofLex a)) q (fun a b => weightedSkewExponent (ofLex b) (ofLex a)) := by
  intro a b
  have h := unit_weighted_entry_commute q L (by rwa [unitBraid_eq_standardR]) (ofLex a) (ofLex b)
  apply (show lowerWeightProducts (K := F) L _ ≤ PBWLeading.lowerWordSpan _ _ _ from ?_) h
  apply Submodule.span_mono
  rintro _ ⟨u, v, huv, rfl⟩
  refine ⟨[toLex u, toLex v], ?_, ?_⟩
  · simpa only [PBWLeading.wordWeight_cons, PBWLeading.wordWeight_nil, ofLex_toLex, Nat.add_zero] using huv
  · simp [PBWLeading.wordValue]

end QuantumCharacteristicIdentities.StandardPBW
