import MatrixCompletion.Foundations

/-! # Row misses under independent Bernoulli sampling -/
namespace MatrixCompletion.Minimax
noncomputable section
open scoped BigOperators
open Finset Classical

private def rowMask {n : ℕ} : Sample n n ≃ (Fin n → Fin n → Bool) where
  toFun Ω i j := decide ((i,j) ∈ Ω)
  invFun b := univ.filter fun e => b e.1 e.2
  left_inv _ := by ext; simp
  right_inv b := by funext i j; cases h : b i j <;> simp [h]

private def bit (p : ℝ) (b : Bool) := if b then p else 1-p

private theorem weight_rows {n : ℕ} (p : ℝ) (Ω : Sample n n) :
    bernoulliWeight p Ω = ∏ i, ∏ j, bit p (rowMask Ω i j) := by
  classical
  rw [← Fintype.prod_prod_type (f := fun e : Entry n n => bit p (rowMask Ω e.1 e.2))]
  change _ = ∏ e : Entry n n, if decide (e ∈ Ω) then p else 1-p
  simp only [decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp [bernoulliWeight, ← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset (subset_univ Ω),
    Entry]

private def misses {n : ℕ} (s : Finset (Fin n)) (b : Fin n → Bool) : Prop :=
  ∀ j ∈ s, b j = false

private theorem row_miss_mass {n : ℕ} (p : ℝ) (s : Finset (Fin n)) :
    (∑ b : Fin n → Bool, (∏ j, bit p (b j)) * (if misses s b then 1 else 0)) =
      (1-p)^s.card := by
  classical
  let f (j : Fin n) (v : Bool) : ℝ := if j ∈ s ∧ v = true then 0 else bit p v
  have term (b : Fin n → Bool) : (∏ j, bit p (b j)) * (if misses s b then 1 else 0) =
      ∏ j, f j (b j) := by
    by_cases h : misses s b
    · simp only [if_pos h, mul_one]
      exact prod_congr rfl fun j _ => by
        by_cases hj : j ∈ s <;> simp [f, hj, h j]
    · obtain ⟨j,hj,hb⟩ : ∃ j ∈ s, b j = true := by
        simpa [misses] using h
      rw [if_neg h, mul_zero, prod_eq_zero (mem_univ j) (by simp [f,hj,hb])]
  simp_rw [term]
  rw [← Fintype.prod_sum]
  have total (j : Fin n) : (∑ v, f j v) = if j ∈ s then 1-p else 1 := by
    by_cases hj : j ∈ s <;> simp [f, bit, hj]
  simp_rw [total]
  simp

def Missed {n : ℕ} (active : Finset (Fin n)) (s : Fin n → Finset (Fin n))
    (Ω : Sample n n) := ∃ i ∈ active, ∀ j ∈ s i, (i,j) ∉ Ω

/-- The rows use disjoint Bernoulli coordinates, even when their column supports overlap. -/
theorem missed_probability {n : ℕ} (p : ℝ) (active : Finset (Fin n))
    (s : Fin n → Finset (Fin n)) :
    eventProbability p (Missed active s) = 1 - ∏ i ∈ active, (1-(1-p)^(s i).card) := by
  classical
  let keep (i : Fin n) (b : Fin n → Bool) : ℝ :=
    if i ∈ active ∧ misses (s i) b then 0 else 1
  have indicator (Ω : Sample n n) :
      (if Missed active s Ω then (0:ℝ) else 1) = ∏ i, keep i (rowMask Ω i) := by
    by_cases h : Missed active s Ω
    · obtain ⟨i,hi,hm⟩ := h
      rw [if_pos (show Missed active s Ω from ⟨i,hi,hm⟩)]
      exact (prod_eq_zero (mem_univ i) (by simpa [keep,hi,misses,rowMask] using hm)).symm
    · rw [if_neg h]
      symm
      apply prod_eq_one
      intro i _
      have : ¬(i ∈ active ∧ misses (s i) (rowMask Ω i)) := by
        rintro ⟨hi,hm⟩
        exact h ⟨i,hi,fun j hj => by simpa [rowMask] using hm j hj⟩
      simp [keep,this]
  have row (i : Fin n) : (∑ b : Fin n → Bool, (∏ j, bit p (b j)) * keep i b) =
      if i ∈ active then 1-(1-p)^(s i).card else 1 := by
    have total : (∑ b : Fin n → Bool, ∏ j, bit p (b j)) = 1 := by
      rw [← Fintype.prod_sum]; simp [bit]
    by_cases hi : i ∈ active
    · rw [if_pos hi, ← row_miss_mass p (s i)]
      conv_rhs => lhs; rw [← total]
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro b _
      by_cases h : misses (s i) b <;> simp [keep,hi,h]
    · simpa [keep,hi] using total
  have comp : (∑ Ω : Sample n n, bernoulliWeight p Ω * (if Missed active s Ω then 0 else 1)) =
      ∏ i ∈ active, (1-(1-p)^(s i).card) := by
    simp_rw [indicator, weight_rows, ← prod_mul_distrib]
    rw [Equiv.sum_comp rowMask (fun b => ∏ i, (∏ j, bit p (b i j)) * keep i (b i)),
      ← Fintype.prod_sum (fun i (b : Fin n → Bool) => (∏ j, bit p (b j)) * keep i b)]
    simp_rw [row]
    simp
  rw [← comp]
  conv_rhs => lhs; rw [← sum_bernoulliWeight (n₁ := n) (n₂ := n) p]
  rw [← sum_sub_distrib]
  unfold eventProbability
  apply sum_congr rfl
  intro Ω _
  split_ifs <;> ring

end
end MatrixCompletion.Minimax
