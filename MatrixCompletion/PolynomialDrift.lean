import MatrixCompletion.DegreeTwoEntries
import MatrixCompletion.ReferenceDrift

/-! # The perpendicular component of the finite polynomial certificate -/

namespace MatrixCompletion.Online
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

/-- The value of the off-tangent certificate after a finite number of Richardson steps. -/
def polynomialValue (S : CompactSVD M r) (p : ℝ) (m : ℕ) (Ω : Sample n₁ n₂) : Mat n₁ n₂ :=
  tangentPerpProj S (bernoulliSample p Ω (prefixPolynomial S p Ω m).val)

end
end MatrixCompletion.Online
