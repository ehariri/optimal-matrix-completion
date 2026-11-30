import MatrixCompletion.Foundations

/-! # Independent probability estimates for the square recovery theorem -/

namespace MatrixCompletion.SampleReuse
open scoped BigOperators
noncomputable section

theorem eventProbability_one {n₁ n₂ : ℕ} (E : Sample n₁ n₂ → Prop)
    (h : E Finset.univ) : eventProbability 1 E = 1 := by
  classical
  unfold eventProbability
  rw [Finset.sum_eq_single Finset.univ]
  · simp [h, bernoulliWeight, Entry]
  · intro Ω _ hΩ
    have hlt : Ω.card < n₁ * n₂ := by
      simpa [Entry] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hΩ)
    simp [bernoulliWeight, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · simp

end
end MatrixCompletion.SampleReuse
