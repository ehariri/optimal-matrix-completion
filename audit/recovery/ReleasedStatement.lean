import MatrixCompletion

namespace IndependentAudit
open MatrixCompletion

-- Compare proof syntax because proof irrelevance identifies all proofs of InformationLimit.
#guard_expr (value_of% matrix_completion_information_limit) =ₛ
  (⟨274877906944, 3, by norm_num, by norm_num, recovery_at_release_constants⟩ : InformationLimit)

def ReleasedClaim : Prop :=
  ∀ (n₁ n₂ r : ℕ) (M : Mat n₁ n₂) (S : CompactSVD M r) (μ p : ℝ),
    0 < n₁ → 0 < n₂ → 0 < r → 1 ≤ μ → 0 ≤ p → p ≤ 1 → Incoherent S μ →
    (2 : ℝ)^38 * μ * (r : ℝ) * Real.log ((n₁ : ℝ) + n₂) / (↑(min n₁ n₂) : ℝ) ≤ p →
    1 - Real.rpow ((n₁ : ℝ) + n₂) (-(3 : ℝ)) ≤ successProbability p M

theorem released_exact_constants : ReleasedClaim := by
  unfold ReleasedClaim
  rw [show (2 : ℝ)^38 = 274877906944 by norm_num]
  exact recovery_at_release_constants

end IndependentAudit
