import MatrixCompletion.TerminalSingleRepeatTraceMatrix

/-! # Markov's inequality and the union bound on a finite Bernoulli mask -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {m n : ℕ} {p : ℝ}

/-- A bad event on which a scalar exceeds its threshold is controlled by any moment. -/
theorem tail_of_moment (hp : 0 ≤ p) (hp₁ : p ≤ 1) {z δ : ℝ} (hz : 0 < z) {s : ℕ}
    {E : Sample m n → Prop} {x : Sample m n → ℝ} (xn : ∀ Ω, 0 ≤ x Ω)
    (large : ∀ Ω, E Ω → z ≤ x Ω)
    (moment : ∑ Ω, bernoulliWeight p Ω * (x Ω)^s ≤ δ*z^s) : eventProbability p E ≤ δ := by
  apply le_of_mul_le_mul_right (a := z^s) _ (pow_pos hz s)
  rw [eventProbability, Finset.sum_mul]
  refine (Finset.sum_le_sum fun Ω _ => ?_).trans moment
  have w := bernoulliWeight_nonneg hp hp₁ Ω
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (large Ω h) s) w
  · simpa using mul_nonneg w (pow_nonneg (xn Ω) s)

/-- Membership in at least one bad event suffices for the finite union bound. -/
theorem tail_of_union {ι : Type*} (s : Finset ι) {E : Sample m n → Prop}
    (F : ι → Sample m n → Prop) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (cover : ∀ Ω, E Ω → ∃ i ∈ s, F i Ω) :
    eventProbability p E ≤ ∑ i ∈ s, eventProbability p (F i) := by
  simp only [eventProbability]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun Ω _ => ?_
  have nn (i : ι) (_ : i ∈ s) : 0 ≤ if F i Ω then bernoulliWeight p Ω else 0 :=
    by split_ifs <;> simp [bernoulliWeight_nonneg hp hp₁]
  split_ifs with h
  · obtain ⟨i, hi, bad⟩ := cover Ω h
    simpa only [if_pos bad] using Finset.single_le_sum nn hi
  · exact Finset.sum_nonneg nn

end
end MatrixCompletion.Online.Register
