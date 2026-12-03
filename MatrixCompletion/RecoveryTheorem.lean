import MatrixCompletion.EndpointMoment
import MatrixCompletion.FiniteCertificate
import MatrixCompletion.CutoffPolynomial

/-! # Exact nuclear-norm recovery at the single-log sampling rate -/
namespace MatrixCompletion
open Online SampleReuse
noncomputable section

/-- Recovery at the explicit witnesses used in the information-limit theorem. -/
theorem recovery_at_release_constants
    (n₁ n₂ r : ℕ) (M : Mat n₁ n₂) (S : CompactSVD M r) (μ p : ℝ)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hr : 0 < r)
    (hμ : 1 ≤ μ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hi : Incoherent S μ)
    (rate : 274877906944 * μ * (r : ℝ) * Real.log ((n₁ : ℝ) + n₂) / (↑(min n₁ n₂) : ℝ) ≤ p) :
    1 - Real.rpow ((n₁ : ℝ) + n₂) (-(3 : ℝ)) ≤ successProbability p M := by
  let D := (n₁ : ℝ) + n₂
  have dim : 2 ≤ D := by dsimp [D]; exact_mod_cast (by omega : 2 ≤ n₁+n₂)
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  have hdim : 0 < ((min n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast lt_min h₁ h₂
  have pos : 0 < p := lt_of_lt_of_le (by
    change 0 < 274877906944 * μ * (r : ℝ) * Real.log D / _; positivity) rate
  change 1 - D ^ (-(3 : ℝ)) ≤ _
  rw [Real.rpow_neg (by linarith : 0 ≤ D)]
  norm_num only [Real.rpow_ofNat, ← inv_pow]
  rcases hp₁.lt_or_eq with interior | rfl
  · classical
    have hE := Register.endpoint_moment_tail S h₁ h₂ hr hμ hi pos hp₁ rate
    have hF := Register.cutoff_polynomial_tail S h₁ h₂ hr hμ hi pos hp₁ rate
    have total : 1 ≤ successProbability p M +
        eventProbability p (fun Ω => ¬OperatorNormLE (LocalIsometryProof.centeredSum S p Ω) (1/16)) +
        eventProbability p (fun Ω => ¬OperatorNormLE (polynomialValue S p (Nat.log 4 (n₁+n₂)) Ω) (3/8)) := by
      conv_lhs => rw [← sum_bernoulliWeight (n₁ := n₁) (n₂ := n₂) p]
      unfold successProbability eventProbability
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun Ω _ => ?_
      have hw := bernoulliWeight_nonneg hp hp₁ Ω
      split_ifs <;> first
        | linarith
        | exact False.elim (‹¬UniqueRecovery Ω M› (recovery_of_cutoff_at_rate S h₁ h₂ hr hμ pos hp₁ rate Ω ‹_› ‹_›))
    have shrink : D⁻¹^9 ≤ (1/2:ℝ)^6 * D⁻¹^3 := by
      rw [show (9:ℕ) = 6+3 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) dim) 6)
        (by positivity)
    linarith [show (0:ℝ) ≤ D⁻¹^3 by positivity]
  · rw [show successProbability 1 M = 1 from eventProbability_one _ (uniqueRecovery_univ M)]
    linarith [show (0:ℝ) ≤ D⁻¹^3 by positivity]

/-- Incoherence and independent Bernoulli sampling at the single-log rate suffice
for unique nuclear-norm recovery with polynomially high probability. -/
theorem matrix_completion_information_limit : InformationLimit :=
  ⟨274877906944, 3, by norm_num, by norm_num, recovery_at_release_constants⟩

end
end MatrixCompletion
