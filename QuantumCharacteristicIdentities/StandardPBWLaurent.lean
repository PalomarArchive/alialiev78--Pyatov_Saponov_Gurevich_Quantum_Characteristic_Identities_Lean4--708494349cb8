module

public import QuantumCharacteristicIdentities.StandardPBWSpanning
public import QuantumCharacteristicIdentities.SemiclassicalDiagonal

/-! # Straightening over the Laurent parameter ring -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open scoped LaurentPolynomial
open LaurentPolynomial (T)

variable {K I : Type*} [Field K] [LinearOrder I]

/-- The Laurent indeterminate, with its inverse. -/
noncomputable def laurentParameter : (K[T;T⁻¹])ˣ :=
  ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩

theorem laurentBraid_eq_unitBraid :
    standardLaurentBraid (K := K) (I := I) = unitBraid (laurentParameter (K := K)) := by
  ext a b
  rfl

variable [Fintype I]

/-- The ordered monomials span the reflection algebra over the Laurent ring itself. -/
theorem laurentOrderedWordSpan_eq_top :
    let R := standardLaurentBraid (K := K) (I := I)
    let L := Reflection.generators R
    Submodule.span K[T;T⁻¹] {x | ∃ w : List (I × I),
      w.Pairwise (fun u v => toLex u ≤ toLex v) ∧ x = wordProduct L w} = ⊤ :=
  orderedWordSpan_eq_top_of_braid laurentParameter _ laurentBraid_eq_unitBraid

/-- Each Laurent word straightens in its own degree, with Laurent coefficients. -/
theorem laurentWordProduct_mem_orderedDegreeSpan (w : List (I × I)) :
    let R := standardLaurentBraid (K := K) (I := I)
    let L := Reflection.generators R
    wordProduct L w ∈ orderedDegreeSpan (K := K[T;T⁻¹]) L w.length := by
  intro R L
  apply unit_wordProduct_mem_orderedDegreeSpan (laurentParameter (K := K)) L _ w
  rw [← laurentBraid_eq_unitBraid]
  exact Reflection.generators_satisfy R

end QuantumCharacteristicIdentities.StandardPBW
