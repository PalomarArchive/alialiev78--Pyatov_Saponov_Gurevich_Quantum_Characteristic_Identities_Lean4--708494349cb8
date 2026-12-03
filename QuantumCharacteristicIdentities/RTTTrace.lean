module

public import QuantumCharacteristicIdentities.Trace
public import QuantumCharacteristicIdentities.RightTrace
public import Mathlib.Algebra.Algebra.Opposite

/-! # Closed RTT braidings and the antipode trace weight

Equations (2.8) and (2.9) of Gurevich, Pyatov and Saponov follow from
the RTT relation, the inverse generator matrix, and the first partial
transpose of the unbraided R-matrix.
-/

@[expose] public section

namespace QuantumCharacteristicIdentities.Trace

open scoped BigOperators

variable {K B I : Type*} [CommSemiring K] [Semiring B] [Algebra K B]
  [Fintype I] [DecidableEq I]

/-- Apply the flip to the output of the braided R-matrix. -/
def unbraid (R : Matrix (I × I) (I × I) K) : Matrix (I × I) (I × I) K :=
  fun a b => R a.swap b

/-- Partially transpose the first tensor coordinate. -/
def transposeFirst (M : Matrix (I × I) (I × I) B) : Matrix (I × I) (I × I) B :=
  fun a b => M (b.1, a.2) (a.1, b.2)

/-- Apply the matrix on the second tensor coordinate. -/
def liftSecond (T : Matrix I I B) : Matrix (I × I) (I × I) B :=
  fun a b => if a.1 = b.1 then T a.2 b.2 else 0

theorem liftSecond_mul (S T : Matrix I I B) :
    liftSecond (S * T) = liftSecond S * liftSecond T := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [liftSecond, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  by_cases h : a = b
  · subst b
    simp [Finset.sum_ite_irrel, mul_ite]
  · simp [Finset.sum_ite_irrel, h, mul_ite]

omit [Fintype I] in
theorem liftSecond_one : liftSecond (1 : Matrix I I B) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b <;> simp [liftSecond, Matrix.one_apply, Prod.ext_iff, h]

/-- The unbraided form of the RTT relations in (2.7). -/
def SatisfiesRTT (R : Matrix (I × I) (I × I) K) (T : Matrix I I B) : Prop :=
  mapScalar (unbraid R) * liftFirst T * liftSecond T =
    liftSecond T * liftFirst T * mapScalar (unbraid R)

private theorem transposeFirst_liftSecond_mul (S : Matrix I I B)
    (M : Matrix (I × I) (I × I) B) :
    transposeFirst (liftSecond S * M) = liftSecond S * transposeFirst M := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [transposeFirst, liftSecond, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_irrel]

private theorem transposeFirst_mul_liftSecond (M : Matrix (I × I) (I × I) B)
    (S : Matrix I I B) :
    transposeFirst (M * liftSecond S) = transposeFirst M * liftSecond S := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [transposeFirst, liftSecond, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite,
    Finset.sum_ite_irrel]

private theorem transposeFirst_scalar_mul_liftFirst (U : Matrix (I × I) (I × I) K)
    (T : Matrix I I B) :
    transposeFirst (mapScalar U * liftFirst T) =
      liftFirst T.transpose * mapScalar (transposeFirst U) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [transposeFirst, mapScalar, Matrix.mul_apply, Matrix.map_apply,
    Fintype.sum_prod_type, liftFirst, Matrix.transpose_apply, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Algebra.commutes (U (b, i) (t, j)) (T t a)

private theorem transposeFirst_liftFirst_mul_scalar (T : Matrix I I B)
    (U : Matrix (I × I) (I × I) K) :
    transposeFirst (liftFirst T * mapScalar U) =
      mapScalar (transposeFirst U) * liftFirst T.transpose := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [transposeFirst, mapScalar, Matrix.mul_apply, Matrix.map_apply,
    Fintype.sum_prod_type, liftFirst, Matrix.transpose_apply, mul_ite, ite_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (Algebra.commutes (U (t, i) (a, j)) (T b t)).symm

/-- The partially transposed RTT relation (2.8), for an inverse generator
matrix S and the scalar inverse of the closedness matrix. -/
theorem inverse_transpose_rtt
    (R inv : Matrix (I × I) (I × I) K) (T S : Matrix I I B)
    (hRTT : SatisfiesRTT R T) (hTS : T * S = 1) (hST : S * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) :
    mapScalar inv * liftSecond S * liftFirst T.transpose =
      liftFirst T.transpose * liftSecond S * mapScalar inv := by
  let U := mapScalar (A := B) (unbraid R)
  let t₁ : Matrix (I × I) (I × I) B := liftFirst T
  let t₂ := liftSecond T
  let s₂ := liftSecond S
  have h₁ : t₂ * s₂ = 1 := by rw [← liftSecond_mul, hTS, liftSecond_one]
  have h₂ : s₂ * t₂ = 1 := by rw [← liftSecond_mul, hST, liftSecond_one]
  have hRTT' : U * t₁ * t₂ = t₂ * t₁ * U := hRTT
  have hCross : s₂ * U * t₁ = t₁ * U * s₂ := by
    calc
      s₂ * U * t₁ = s₂ * (U * t₁ * t₂) * s₂ := by
        simp only [mul_assoc, h₁, mul_one]
      _ = s₂ * (t₂ * t₁ * U) * s₂ := by rw [hRTT']
      _ = t₁ * U * s₂ := by simp only [← mul_assoc, h₂, one_mul]
  let W := mapScalar (A := B) (firstTransposeUnbraided R)
  let V := mapScalar (A := B) inv
  let t₁t : Matrix (I × I) (I × I) B := liftFirst T.transpose
  have hVW : V * W = 1 := by rw [← mapScalar_mul, hLeft, mapScalar_one]
  have hWV : W * V = 1 := by rw [← mapScalar_mul, hRight, mapScalar_one]
  have h := congrArg transposeFirst hCross
  change transposeFirst (s₂ * U * t₁) = transposeFirst (t₁ * U * s₂) at h
  rw [mul_assoc s₂] at h
  change transposeFirst (liftSecond S * (mapScalar (unbraid R) * liftFirst T)) =
    transposeFirst (liftFirst T * mapScalar (unbraid R) * liftSecond S) at h
  rw [transposeFirst_liftSecond_mul, transposeFirst_scalar_mul_liftFirst,
    transposeFirst_mul_liftSecond, transposeFirst_liftFirst_mul_scalar] at h
  have hp : s₂ * t₁t * W = W * t₁t * s₂ := by
    exact (mul_assoc _ _ _).trans h
  change V * s₂ * t₁t = t₁t * s₂ * V
  calc
    V * s₂ * t₁t = V * (s₂ * t₁t * W) * V := by
      simp only [mul_assoc, hWV, mul_one]
    _ = V * (W * t₁t * s₂) * V := by rw [hp]
    _ = t₁t * s₂ * V := by simp only [← mul_assoc, hVW, one_mul]

/-- Contract equal output coordinates of the partially transposed RTT
relation, in the index order of the weight C. -/
private def contractOutput (M : Matrix (I × I) (I × I) B) : Matrix I I B :=
  fun i j => ∑ t, M (j, i) (t, t)

private theorem liftSecond_mul_liftFirst_entry (S T : Matrix I I B) (i j a b : I) :
    (liftSecond S * liftFirst T : Matrix (I × I) (I × I) B) (i, j) (a, b) =
      S j b * T i a := by
  simp [Matrix.mul_apply, liftSecond, liftFirst, Fintype.sum_prod_type, mul_ite, ite_mul]

private theorem liftFirst_mul_liftSecond_entry (T S : Matrix I I B) (i j a b : I) :
    (liftFirst T * liftSecond S : Matrix (I × I) (I × I) B) (i, j) (a, b) =
      T i a * S j b := by
  simp [Matrix.mul_apply, liftSecond, liftFirst, Fintype.sum_prod_type, mul_ite,
    ite_mul, Finset.sum_ite_irrel]

private theorem contractOutput_inv_mul (inv : Matrix (I × I) (I × I) K)
    (T S : Matrix I I B) (hST : S * T = 1) :
    contractOutput (mapScalar inv * liftSecond S * liftFirst T.transpose) =
      mapScalar (weightOfInverse inv) := by
  ext i j
  rw [Matrix.mul_assoc]
  have hEntry (a b : I) :
      (∑ t, S b t * T t a) = if b = a then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix I I B => M b a) hST
  have hM (p : I × I) (t : I) :
      (liftSecond S * liftFirst T.transpose : Matrix (I × I) (I × I) B) p (t, t) =
        S p.2 t * T t p.1 := by
    obtain ⟨a, b⟩ := p
    exact liftSecond_mul_liftFirst_entry S T.transpose a b t t
  simp only [contractOutput, Matrix.mul_apply (M := mapScalar (A := B) inv), hM]
  simp only [mapScalar, Matrix.map_apply, weightOfInverse, map_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hEntry, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Contraction of (2.8) and the matrix inverse relation. -/
theorem weight_of_inverse_entry
    (R inv : Matrix (I × I) (I × I) K) (T S : Matrix I I B)
    (hRTT : SatisfiesRTT R T) (hTS : T * S = 1) (hST : S * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) (i j : I) :
    algebraMap K B (weightOfInverse inv i j) =
      ∑ a, ∑ b, (T a j * S i b) * algebraMap K B (weightOfInverse inv b a) := by
  have he := congrArg contractOutput (inverse_transpose_rtt R inv T S hRTT hTS hST hLeft hRight)
  rw [contractOutput_inv_mul inv T S hST] at he
  have hp := congrArg (fun M : Matrix I I B => M i j) he
  change algebraMap K B (weightOfInverse inv i j) =
    ∑ t, (liftFirst T.transpose * liftSecond S * mapScalar inv : Matrix (I × I) (I × I) B)
      (j, i) (t, t) at hp
  have hM (p : I × I) :
      (liftFirst T.transpose * liftSecond S : Matrix (I × I) (I × I) B) (j, i) p =
        T p.1 j * S i p.2 := by
    obtain ⟨a, b⟩ := p
    exact liftFirst_mul_liftSecond_entry T.transpose S j i a b
  simp only [Matrix.mul_apply (N := mapScalar (A := B) inv), hM] at hp
  simp only [mapScalar, Matrix.map_apply] at hp
  rw [Finset.sum_comm] at hp
  simpa only [← Finset.mul_sum, ← map_sum, Fintype.sum_prod_type, weightOfInverse] using hp

/-- The additive map underlying a scalar-linear algebra anti-endomorphism. -/
def antipodeMap (σ : B →ₐ[K] Bᵐᵒᵖ) : B →+ B :=
  MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp σ.toAddMonoidHom

theorem antipodeMap_mul (σ : B →ₐ[K] Bᵐᵒᵖ) (x y : B) :
    antipodeMap σ (x * y) = antipodeMap σ y * antipodeMap σ x := by
  change MulOpposite.unop (σ (x * y)) = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

theorem antipodeMap_algebraMap (σ : B →ₐ[K] Bᵐᵒᵖ) (a : K) :
    antipodeMap σ (algebraMap K B a) = algebraMap K B a := by
  change MulOpposite.unop (σ (algebraMap K B a)) = _
  rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

/-- Apply the antipode entrywise to a matrix. -/
def antipodeEntries (σ : B →ₐ[K] Bᵐᵒᵖ) (T : Matrix I I B) : Matrix I I B :=
  T.map (antipodeMap σ)

/-- The antipode-square relation for the trace weight C, equation (2.9).
The scalar-linear anti-endomorphism is supplied with the two antipode
identities on the RTT generator matrix. -/
theorem antipode_sq_mul_weight
    (σ : B →ₐ[K] Bᵐᵒᵖ) (R inv : Matrix (I × I) (I × I) K) (T : Matrix I I B)
    (hRTT : SatisfiesRTT R T)
    (hTS : T * antipodeEntries σ T = 1) (hST : antipodeEntries σ T * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) :
    antipodeEntries σ (antipodeEntries σ T) * mapScalar (weightOfInverse inv) =
      mapScalar (weightOfInverse inv) * T := by
  let S := antipodeEntries σ T
  let S₂ := antipodeEntries σ S
  let C := weightOfInverse inv
  let C' := mapScalar (A := B) C
  have hST' : S * T = 1 := hST
  have he : C' = S₂ * C' * S := by
    ext i j
    have h := congrArg (antipodeMap σ) (weight_of_inverse_entry R inv T S hRTT hTS hST
      hLeft hRight i j)
    simp only [antipodeMap_algebraMap, map_sum, antipodeMap_mul] at h
    change C' i j = ∑ a, ∑ b, C' b a * (S₂ i b * S a j) at h
    change C' i j = (S₂ * C' * S) i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine h.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    change algebraMap K B (C b a) * (S₂ i b * S a j) =
      (S₂ i b * algebraMap K B (C b a)) * S a j
    rw [← mul_assoc, Algebra.commutes]
  calc
    S₂ * C' = (S₂ * C' * S) * T := by simp only [mul_assoc, hST', mul_one]
    _ = C' * T := by rw [← he]

private def contractInput (M : Matrix (I × I) (I × I) B) : Matrix I I B :=
  fun i j => ∑ t, M (t, t) (i, j)

private theorem contractInput_mul_inv (inv : Matrix (I × I) (I × I) K)
    (T S : Matrix I I B) (hTS : T * S = 1) :
    contractInput (liftFirst T.transpose * liftSecond S * mapScalar inv) =
      mapScalar (rightWeightOfInverse inv) := by
  ext i j
  have hEntry (a b : I) :
      (∑ t, T a t * S t b) = if a = b then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix I I B => M a b) hTS
  have hM (p : I × I) (t : I) :
      (liftFirst T.transpose * liftSecond S : Matrix (I × I) (I × I) B) (t, t) p =
        T p.1 t * S t p.2 := by
    obtain ⟨a, b⟩ := p
    exact liftFirst_mul_liftSecond_entry T.transpose S t t a b
  simp only [contractInput, Matrix.mul_apply (N := mapScalar (A := B) inv), hM]
  simp only [mapScalar, Matrix.map_apply, rightWeightOfInverse, map_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hEntry, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The opposite contraction of (2.8), giving the entries of B. -/
theorem right_weight_of_inverse_entry
    (R inv : Matrix (I × I) (I × I) K) (T S : Matrix I I B)
    (hRTT : SatisfiesRTT R T) (hTS : T * S = 1) (hST : S * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) (i j : I) :
    algebraMap K B (rightWeightOfInverse inv i j) =
      ∑ a, ∑ b, algebraMap K B (rightWeightOfInverse inv a b) * (S b j * T i a) := by
  have he := congrArg contractInput (inverse_transpose_rtt R inv T S hRTT hTS hST hLeft hRight)
  rw [contractInput_mul_inv inv T S hTS] at he
  have hp := congrArg (fun M : Matrix I I B => M i j) he.symm
  change algebraMap K B (rightWeightOfInverse inv i j) =
    ∑ t, (mapScalar inv * liftSecond S * liftFirst T.transpose : Matrix (I × I) (I × I) B)
      (t, t) (i, j) at hp
  rw [Matrix.mul_assoc] at hp
  have hM (p : I × I) :
      (liftSecond S * liftFirst T.transpose : Matrix (I × I) (I × I) B) p (i, j) =
        S p.2 j * T i p.1 := by
    obtain ⟨a, b⟩ := p
    exact liftSecond_mul_liftFirst_entry S T.transpose a b i j
  simp only [Matrix.mul_apply (M := mapScalar (A := B) inv), hM] at hp
  simp only [mapScalar, Matrix.map_apply] at hp
  rw [Finset.sum_comm] at hp
  simpa only [← Finset.sum_mul, ← map_sum, Fintype.sum_prod_type, rightWeightOfInverse] using hp

/-- The C contraction of RTT, written as an identity for transposed inverse
generator matrices. No antipode has to be given beforehand. -/
theorem transpose_mul_weight_mul_inverse_transpose
    (R inv : Matrix (I × I) (I × I) K) (T S : Matrix I I B)
    (hRTT : SatisfiesRTT R T) (hTS : T * S = 1) (hST : S * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) :
    T.transpose * (mapScalar (weightOfInverse inv) : Matrix I I B).transpose * S.transpose =
      (mapScalar (weightOfInverse inv) : Matrix I I B).transpose := by
  ext j i
  have h := (weight_of_inverse_entry R inv T S hRTT hTS hST hLeft hRight i j).symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mapScalar, Matrix.map_apply,
    Finset.sum_mul]
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, Algebra.commutes (weightOfInverse inv b a) (S i b), ← mul_assoc]

/-- The B contraction of RTT gives the transposed identity in the other
order. Together these identities construct the antipode on inverse RTT. -/
theorem inverse_transpose_mul_rightWeight_mul_transpose
    (R inv : Matrix (I × I) (I × I) K) (T S : Matrix I I B)
    (hRTT : SatisfiesRTT R T) (hTS : T * S = 1) (hST : S * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) :
    S.transpose * (mapScalar (rightWeightOfInverse inv) : Matrix I I B).transpose * T.transpose =
      (mapScalar (rightWeightOfInverse inv) : Matrix I I B).transpose := by
  ext j i
  have h := (right_weight_of_inverse_entry R inv T S hRTT hTS hST hLeft hRight i j).symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mapScalar, Matrix.map_apply,
    Finset.sum_mul]
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Algebra.commutes (rightWeightOfInverse inv a b), mul_assoc]

/-- The antipode-square relation for the right trace weight B, (2.10). -/
theorem right_weight_mul_antipode_sq
    (σ : B →ₐ[K] Bᵐᵒᵖ) (R inv : Matrix (I × I) (I × I) K) (T : Matrix I I B)
    (hRTT : SatisfiesRTT R T)
    (hTS : T * antipodeEntries σ T = 1) (hST : antipodeEntries σ T * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) :
    mapScalar (rightWeightOfInverse inv) * antipodeEntries σ (antipodeEntries σ T) =
      T * mapScalar (rightWeightOfInverse inv) := by
  let S := antipodeEntries σ T
  let S₂ := antipodeEntries σ S
  let D := rightWeightOfInverse inv
  let D' := mapScalar (A := B) D
  have hTS' : T * S = 1 := hTS
  have he : D' = S * (D' * S₂) := by
    ext i j
    have h := congrArg (antipodeMap σ) (right_weight_of_inverse_entry R inv T S hRTT hTS hST
      hLeft hRight i j)
    simp only [antipodeMap_algebraMap, map_sum, antipodeMap_mul] at h
    change D' i j = ∑ a, ∑ b, (S i a * S₂ b j) * D' a b at h
    change D' i j = (S * (D' * S₂)) i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine h.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    change (S i a * S₂ b j) * algebraMap K B (D a b) =
      S i a * (algebraMap K B (D a b) * S₂ b j)
    rw [mul_assoc, Algebra.commutes (D a b) (S₂ b j)]
  calc
    D' * S₂ = T * (S * (D' * S₂)) := by simp only [← mul_assoc, hTS', one_mul]
    _ = T * D' := by rw [← he]

/-- The product BC of the two trace weights commutes with the RTT matrix. -/
theorem weights_product_commute_rtt
    (σ : B →ₐ[K] Bᵐᵒᵖ) (R inv : Matrix (I × I) (I × I) K) (T : Matrix I I B)
    (hRTT : SatisfiesRTT R T)
    (hTS : T * antipodeEntries σ T = 1) (hST : antipodeEntries σ T * T = 1)
    (hLeft : inv * firstTransposeUnbraided R = 1)
    (hRight : firstTransposeUnbraided R * inv = 1) :
    Commute (mapScalar (rightWeightOfInverse inv * weightOfInverse inv)) T := by
  change mapScalar (rightWeightOfInverse inv * weightOfInverse inv) * T =
    T * mapScalar (rightWeightOfInverse inv * weightOfInverse inv)
  rw [mapScalar_mul, Matrix.mul_assoc, ← antipode_sq_mul_weight σ R inv T hRTT hTS hST hLeft hRight,
    ← Matrix.mul_assoc, right_weight_mul_antipode_sq σ R inv T hRTT hTS hST hLeft hRight,
    Matrix.mul_assoc]

end QuantumCharacteristicIdentities.Trace
