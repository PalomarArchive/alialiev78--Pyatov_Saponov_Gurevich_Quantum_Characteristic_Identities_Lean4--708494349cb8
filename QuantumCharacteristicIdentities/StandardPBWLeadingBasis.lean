module

public import QuantumCharacteristicIdentities.StandardPBWLeading
public import QuantumCharacteristicIdentities.StandardPBWFiber

/-! # The standard reflection basis indexed by lexicographically ordered letters -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Module

variable {I : Type*} [LinearOrder I]

/-- The ordered-word index of the standard basis is the generic ordered-word
index applied to the lexicographic product of row and column indices. -/
def lexOrderedWordEquiv : PBWLeading.OrderedWord (Lex (I × I)) ≃ OrderedWord I where
  toFun w := ⟨w.val.map ofLex, by
    rw [List.pairwise_map]
    simpa only [toLex_ofLex] using w.prop⟩
  invFun w := ⟨w.val.map toLex, List.pairwise_map.mpr w.prop⟩
  left_inv w := Subtype.ext (by
    change (w.val.map ofLex).map toLex = w.val
    rw [List.map_map]
    change w.val.map id = w.val
    simp)
  right_inv w := Subtype.ext (by
    change (w.val.map toLex).map ofLex = w.val
    rw [List.map_map]
    change w.val.map id = w.val
    simp)

variable {K : Type*} [Field K] [CharZero K] [Fintype I]

/-- A letter in the weighted straightening order denotes the corresponding generator. -/
def lexGenerator (q : Kˣ) (a : Lex (I × I)) :
    Reflection.Algebra (standardR (q : K) : Matrix (I × I) (I × I) K) :=
  Reflection.generators (standardR (q : K)) (ofLex a).1 (ofLex a).2

/-- The ordered PBW basis on the generic ordered-word index. -/
noncomputable def lexOrderedBasis (q : Kˣ) :
    Basis (PBWLeading.OrderedWord (Lex (I × I))) K
      (Reflection.Algebra (standardR (q : K) : Matrix (I × I) (I × I) K)) :=
  (standardOrderedBasis q).reindex lexOrderedWordEquiv.symm

@[simp] theorem lexOrderedBasis_apply (q : Kˣ) (w : PBWLeading.OrderedWord (Lex (I × I))) :
    lexOrderedBasis q w = PBWLeading.wordValue (lexGenerator q) w.val := by
  rw [lexOrderedBasis, Basis.reindex_apply, Equiv.symm_symm, standardOrderedBasis_apply]
  change ((w.val.map ofLex).map (fun i => Reflection.generators (standardR (q : K)) i.1 i.2)).prod =
    (w.val.map (lexGenerator q)).prod
  rw [List.map_map]
  rfl

end QuantumCharacteristicIdentities.StandardPBW
