module

public import QuantumCharacteristicIdentities.StandardCenterLeadingReduction
public import QuantumCharacteristicIdentities.StandardPBWDomain
public import QuantumCharacteristicIdentities.StandardPBWStrips
public import QuantumCharacteristicIdentities.StandardPBWCenterCount

/-! # Generation of the standard center from its antidiagonal leading terms -/

@[expose] public section

namespace QuantumCharacteristicIdentities.StandardPBW

open Module PBWLeading

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- An ordered word in the entries of an `(n + 1)`-by-`(n + 1)` matrix. -/
abbrev StandardEntryWord (n : ℕ) := PBWLeading.OrderedWord (Lex (Fin (n + 1) × Fin (n + 1)))

/-- The filtration weight of an ordered matrix-entry word. -/
abbrev standardWordWeight (w : StandardEntryWord n) : ℕ :=
  wordWeight (fun a => entryWeight (ofLex a)) w.val

/-- The row and column indexed multiplicities of an ordered word. -/
abbrev standardWordMultiplicity (w : StandardEntryWord n) (a c : Fin (n + 1)) : ℕ :=
  wordMultiplicity w (toLex (a, c))

theorem standardWordMultiplicity_injective : Function.Injective (standardWordMultiplicity (n := n)) := by
  intro w v h
  apply wordMultiplicity_injective
  ext a
  exact congrFun (congrFun h (ofLex a).1) (ofLex a).2

theorem standardWordMultiplicity_merge (u v : StandardEntryWord n) :
    standardWordMultiplicity (mergeWords u v) = standardWordMultiplicity u + standardWordMultiplicity v := by
  funext a c
  simp only [standardWordMultiplicity, wordMultiplicity_mergeWords, Finsupp.add_apply, Pi.add_apply]

theorem standardWordMultiplicity_antidiagonal (k : Fin (n + 1)) :
    standardWordMultiplicity (pbwAntidiagonalWord k) = pbwStripExponent k := by
  funext a c
  simpa only [standardWordMultiplicity, wordMultiplicity, Multiset.toFinsupp_apply,
    Multiset.coe_count, List.count_eq_countP, Bool.beq_eq_decide_eq] using pbwAntidiagonalWord_count k a c

/-- An ordered product of two basis vectors has a unique top term, indexed
by the sorted concatenation of their words. -/
theorem standardBasisProduct_pureLeading (q : Kˣ) (u v : StandardEntryWord n) :
    HasPureLeading (lexOrderedBasis q) standardWordWeight
      (lexOrderedBasis q u * lexOrderedBasis q v) (mergeWords u v) := by
  classical
  let L := Reflection.generators (standardR (ι := Fin (n + 1)) (q : K))
  have h := standard_filteredSwap q L (Reflection.generators_satisfy _)
  obtain ⟨c, hc⟩ := basisProduct_repr_at_leadingWeight h (lexOrderedBasis q) (lexOrderedBasis_apply q) u v
  have hw : standardWordWeight (mergeWords u v) = standardWordWeight u + standardWordWeight v :=
    wordWeight_mergeWords _ u v
  constructor
  · have hself := hc (mergeWords u v) hw.ge
    rw [ite_eq_left rfl] at hself
    rw [hself]
    exact c.ne_zero
  · intro j hj hne
    have he := hc j (hw ▸ hj)
    rw [ite_eq_right (Ne.symm hne)] at he
    exact he

omit [CharZero K] in
/-- Convert non-root-of-unity in natural exponents to the integer version
used by the leading commutation form. -/
theorem unit_zpow_eq_one_imp_zero {q : Kˣ}
    (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1) (m : ℤ) (hm : q ^ m = 1) : m = 0 := by
  by_cases hn : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    by_contra! hne
    have hp : 0 < k := by omega
    apply hq k hp
    exact congrArg Units.val (by simpa only [zpow_natCast] using hm : q ^ k = 1)
  · obtain ⟨k, h⟩ := Int.exists_eq_neg_ofNat (le_of_not_ge hn)
    have hp : 0 < k := by omega
    rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hm
    exact (hq k hp (congrArg Units.val hm)).elim

local notation "Aq" q => Reflection.Algebra (standardR (ι := Fin (n + 1)) (q : K))

/-- For a central element every maximal-weight PBW exponent is in the
radical of the standard skew form. -/
theorem standardCenter_top_radical (q : Kˣ) (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1)
    {z : Aq q} (hz : z ∈ Subalgebra.center K (Aq q)) (w : StandardEntryWord n)
    (hw : (lexOrderedBasis q).repr z w ≠ 0)
    (hmax : standardWordWeight w = basisWeight (lexOrderedBasis q) standardWordWeight z) :
    ∀ a c, pbwSkewPairing (fun i j => (standardWordMultiplicity w i j : ℤ)) a c = 0 := by
  let L := Reflection.generators (standardR (ι := Fin (n + 1)) (q : K))
  have hswap := standard_filteredSwap q L (Reflection.generators_satisfy _)
  have hrad := central_top_word_radical hswap (lexOrderedBasis q) (lexOrderedBasis_apply q)
    (unit_zpow_eq_one_imp_zero hq) (fun a => Subalgebra.mem_center_iff.mp hz (lexGenerator q a)) w hw
    (fun v hv => (weight_le_basisWeight (lexOrderedBasis q) standardWordWeight hv).trans_eq hmax.symm)
  exact pbwWordExponentMatrix_radical w.val hrad

/-- The radical control of maximal coordinates and one pure lift for each
strip suffice to generate the complete center. -/
theorem standardCenter_eq_adjoin_of_pureLeading (q : Kˣ)
    (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ j, 0 < j → j ≤ n + 1 → newtonWeight (q : K) j ≠ 0)
    (hrad : ∀ z ∈ Subalgebra.center K (Aq q), ∀ w : StandardEntryWord n,
      (lexOrderedBasis q).repr z w ≠ 0 →
      standardWordWeight w = basisWeight (lexOrderedBasis q) standardWordWeight z →
      ∀ a c, pbwSkewPairing (fun i j => (standardWordMultiplicity w i j : ℤ)) a c = 0)
    (hlead : ∀ k : Fin (n + 1), HasPureLeading (lexOrderedBasis q) standardWordWeight
      (universalStandardMinor (q : K) n (k.val + 1)) (pbwAntidiagonalWord k)) :
    Subalgebra.center K (Aq q) =
      Algebra.adjoin K (degreeValues (universalStandardMinor (q : K) n) (n + 1)) := by
  let S := Algebra.adjoin K (degreeValues (universalStandardMinor (q : K) n) (n + 1))
  let Z := Subalgebra.center K (Aq q)
  let b := lexOrderedBasis q (I := Fin (n + 1))
  have hSZ : S ≤ Z := by
    apply Algebra.adjoin_le
    rintro y ⟨i, hi, hin, rfl⟩
    exact standardMinors1995_mem_center q.ne_zero n hdiag hw hin
  have htop (z : Aq q) (hz : z ∈ Z) (w : StandardEntryWord n) (hwz : b.repr z w ≠ 0)
      (hwtop : standardWordWeight w = basisWeight b standardWordWeight z) :
      ∃ y ∈ S, HasPureLeading b standardWordWeight y w := by
    let C := standardWordMultiplicity w
    let empty : StandardEntryWord n := ⟨[], List.Pairwise.nil⟩
    have he : standardWordMultiplicity empty = 0 := by
      funext i j
      rfl
    have hb0 : b empty = 1 := by
      change lexOrderedBasis (I := Fin (n + 1)) q empty = 1
      rw [lexOrderedBasis_apply]
      rfl
    have hone : HasPureLeading b standardWordWeight 1 empty :=
      hb0 ▸ hasPureLeading_basis b standardWordWeight empty
    let E := pureLeadingExponents b standardWordWeight mergeWords standardWordMultiplicity S
      empty he hone standardWordMultiplicity_merge (wordWeight_mergeWords _)
      (standardBasisProduct_pureLeading q)
    have hstrip (k : Fin (n + 1)) : pbwStripExponent k ∈ E := by
      refine ⟨universalStandardMinor (q : K) n (k.val + 1), ?_, pbwAntidiagonalWord k, hlead k, ?_⟩
      · exact Algebra.subset_adjoin ⟨k.val + 1, Nat.succ_pos _, k.isLt, rfl⟩
      · exact standardWordMultiplicity_antidiagonal k
    have hc : C = ∑ k, pbwStripMultiplicity C k • pbwStripExponent k := by
      funext i j
      simp only [Finset.sum_apply, Pi.smul_apply]
      simpa only [nsmul_eq_mul, Nat.cast_id] using
        pbwRadical_nat_eq_sum_strips C (hrad z hz w hwz hwtop) i j
    have hC : C ∈ E := by
      rw [hc]
      exact E.sum_mem (fun k _ => E.nsmul_mem (hstrip k) _)
    obtain ⟨y, hy, v, hl, hv⟩ := hC
    have hvw : v = w := standardWordMultiplicity_injective hv
    exact ⟨y, hy, hvw ▸ hl⟩
  have he : S.toSubmodule = Z.toSubmodule := eq_of_pureLeading_lifts b standardWordWeight _ _ hSZ htop
  exact (Subalgebra.toSubmodule_injective he).symm

theorem standardCenter_eq_adjoin_of_leadingMinors (q : Kˣ)
    (hq : ∀ m : ℕ, 0 < m → (q : K) ^ m ≠ 1)
    (hlead : ∀ k : Fin (n + 1), HasPureLeading (lexOrderedBasis q) standardWordWeight
      (universalStandardMinor (q : K) n (k.val + 1)) (pbwAntidiagonalWord k)) :
    Subalgebra.center K (Aq q) =
      Algebra.adjoin K (degreeValues (universalStandardMinor (q : K) n) (n + 1)) :=
  standardCenter_eq_adjoin_of_pureLeading q (standardParameter_diag_ne_zero_of_not_root_of_unity q hq)
    (fun _k hk _ => newtonWeight_ne_zero_of_not_root_of_unity (q : K) q.ne_zero hq hk)
    (fun _ hz w hw hmax => standardCenter_top_radical q hq hz w hw hmax) hlead

omit [CharZero K] in
/-- If the characteristic coefficients generate the center, their parameter
homomorphism is surjective. -/
theorem standardMinorParameters_surjective_of_eq_adjoin (q : Kˣ)
    (hdiag : (q : K) + (q : K)⁻¹ ≠ 0)
    (hw : ∀ k, 0 < k → k ≤ n + 1 → newtonWeight (q : K) k ≠ 0)
    (hc : Subalgebra.center K (Aq q) =
      Algebra.adjoin K (degreeValues (universalStandardMinor (q : K) n) (n + 1))) :
    Function.Surjective (standardMinorParameters q.ne_zero n hdiag hw) := by
  let f := standardMinorParameters q.ne_zero n hdiag hw
  let g : MvPolynomial (Fin (n + 1)) K →ₐ[K] Aq q := (Subalgebra.center K (Aq q)).val.comp f
  intro x
  have hg : Algebra.adjoin K (degreeValues (universalStandardMinor (q : K) n) (n + 1)) ≤ g.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨k, hk, hkn, rfl⟩
    let j : Fin (n + 1) := ⟨n + 1 - k, by omega⟩
    refine ⟨MvPolynomial.X j, ?_⟩
    change (f (MvPolynomial.X j)).val = _
    rw [show (f (MvPolynomial.X j)).val = universalStandardMinor (q : K) n (n + 1 - j.val) from
      standardMinorParameters_X _ _ _ _ _]
    congr 1
    dsimp [j]
    omega
  have hx : x.val ∈ g.range := hg (hc ▸ x.property)
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, Subtype.ext hp⟩

end

end QuantumCharacteristicIdentities.StandardPBW
