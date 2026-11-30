import MatrixCompletion.LocalIsometry

/-! # Bounding operator norm by Frobenius energy -/

namespace MatrixCompletion.Online.Fluctuations
open scoped BigOperators
noncomputable section

theorem operatorNormLE_of_energy {d₁ d₂ : ℕ} {A : Mat d₁ d₂} {t : ℝ} (ht : 0 ≤ t)
    (h : frobeniusNorm A^2 ≤ t^2) : OperatorNormLE A t := by
  refine ⟨ht, fun x => (Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x).trans ?_⟩
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [frobeniusNorm_sq] at h; simpa [frobeniusInner, sq] using h

end
end MatrixCompletion.Online.Fluctuations
