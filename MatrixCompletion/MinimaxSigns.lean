import MatrixCompletion.MinimaxSampling

/-! # Minimax risk from the sign of an unobserved row -/
namespace MatrixCompletion.Minimax
noncomputable section
open Finset MeasureTheory Classical
open scoped BigOperators

local instance {n : ℕ} : MeasurableSpace (Mat n n) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin n → ℝ))
local instance {n : ℕ} : MeasurableSingletonClass (Mat n n) :=
  inferInstanceAs (MeasurableSingletonClass (Fin n → Fin n → ℝ))

/-- The decoder sees the mask and the zero-filled observations. Its output law allows
arbitrary private randomness, including deterministic decoding by a point mass. -/
abbrev Decoder (n : ℕ) := Sample n n → Mat n n → ProbabilityMeasure (Mat n n)

def failureRisk {n : ℕ} (p : ℝ) (A : Decoder n) (M : Mat n n) : ℝ :=
  ∑ Ω, bernoulliWeight p Ω * (1 - (A Ω (sampleProj Ω M) : Measure (Mat n n)).real {M})

private def sgn (b : Bool) : ℝ := if b then -1 else 1

private def signed {n k : ℕ} (b : Fin n → Bool) (U : Mat n k) : Mat n k :=
  fun i j => sgn (b i) * U i j

private theorem signed_mul {n k l : ℕ} (b : Fin n → Bool) (U : Mat n k) (V : Mat k l) :
    signed b U * V = signed b (U * V) := by
  ext i j; simp [signed, Matrix.mul_apply, ← Finset.mul_sum, mul_assoc]

private def signedSVD {n r : ℕ} {M : Mat n n} (b : Fin n → Bool) (S : CompactSVD M r) :
    CompactSVD (signed b M) r where
  U := signed b S.U
  V := S.V
  σ := S.σ
  orthU := by
    rw [← S.orthU]; ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply sum_congr rfl
    intro k _
    cases h : b k <;> simp [signed,sgn,h]
  orthV := S.orthV
  positive := S.positive
  reconstruct := by rw [signed_mul, signed_mul, ← S.reconstruct]

private def flip {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  let f (b : Fin n → Bool) (k : Fin n) := if k = i then !(b k) else b k
  have h (b) : f (f b) = b := by funext k; by_cases hk : k=i <;> simp [f,hk]
  ⟨f,f,h,h⟩

theorem sign_minimax {n r : ℕ} {μ p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {M : Mat n n} (S : CompactSVD M r) (hi : Incoherent S μ)
    (active : Finset (Fin n)) (cols : Fin n → Finset (Fin n))
    (nonzero : ∀ i ∈ active, ∃ j, M i j ≠ 0)
    (support : ∀ i ∈ active, ∀ j ∉ cols i, M i j = 0)
    (A : Decoder n) :
    ∃ X : Mat n n, ∃ T : CompactSVD X r, Incoherent T μ ∧
      eventProbability p (Missed active cols) / 2 ≤ failureRisk p A X := by
  classical
  let risk (Ω : Sample n n) (b : Fin n → Bool) : ℝ :=
    1 - (A Ω (sampleProj Ω (signed b M)) : Measure (Mat n n)).real {signed b M}
  let N : ℝ := Fintype.card (Fin n → Bool)
  have Npos : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have mask (Ω : Sample n n) :
      (if Missed active cols Ω then N else 0) ≤ 2 * ∑ b, risk Ω b := by
    by_cases h : Missed active cols Ω
    · rw [if_pos h]
      obtain ⟨i,hi,miss⟩ := h
      have pair (b : Fin n → Bool) : 1 ≤ risk Ω b + risk Ω (flip i b) := by
        have obs : sampleProj Ω (signed (flip i b) M) = sampleProj Ω (signed b M) := by
          ext k j
          by_cases hk : k=i
          · subst k
            by_cases hj : j ∈ cols i
            · simp [sampleProj, miss j hj]
            · simp [sampleProj,signed,support i hi j hj]
          · simp [sampleProj,signed,flip,hk]
        have ne : signed b M ≠ signed (flip i b) M := by
          obtain ⟨j,hj⟩ := nonzero i hi
          intro eq
          have atij := congrFun (congrFun eq i) j
          cases hb : b i <;> simp [signed,sgn,flip,hb] at atij <;> exact hj (by linarith)
        let Q : Measure (Mat n n) := A Ω (sampleProj Ω (signed b M))
        haveI : IsProbabilityMeasure Q := (A Ω _).prop
        have dis : Disjoint ({signed b M} : Set _) {signed (flip i b) M} := by simpa
        have bound : Q.real {signed b M} + Q.real {signed (flip i b) M} ≤ 1 := by
          rw [← measureReal_union dis (measurableSet_singleton _)]
          exact measureReal_le_one
        dsimp [risk]; rw [obs]; dsimp [Q] at bound; linarith
      have hs := sum_le_sum (s := univ) fun b _ => pair b
      rw [sum_add_distrib, Equiv.sum_comp (flip i) (risk Ω)] at hs
      simpa [N, two_mul] using hs
    · rw [if_neg h]; apply mul_nonneg (by norm_num)
      exact sum_nonneg fun b _ => sub_nonneg.mpr measureReal_le_one
  have sumBound : N * eventProbability p (Missed active cols) ≤
      2 * ∑ b, failureRisk p A (signed b M) := by
    unfold eventProbability failureRisk
    rw [mul_sum, sum_comm (f := fun b Ω => _), mul_sum]
    apply sum_le_sum
    intro Ω _
    have h := mul_le_mul_of_nonneg_left (mask Ω) (bernoulliWeight_nonneg hp hp₁ Ω)
    dsimp [risk] at h
    rw [← mul_sum]
    split_ifs at * <;> nlinarith only [h]
  obtain ⟨b,hb⟩ : ∃ b, eventProbability p (Missed active cols) / 2 ≤ failureRisk p A (signed b M) := by
    by_contra! bad
    have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun b _ => bad b)
    simp only [sum_const, card_univ, nsmul_eq_mul] at h
    dsimp [N] at sumBound
    linarith
  refine ⟨_, signedSVD b S, ⟨?_, hi.2⟩, hb⟩
  intro i
  cases h : b i <;> simpa [signedSVD,signed,sgn,h] using hi.1 i

end
end MatrixCompletion.Minimax
