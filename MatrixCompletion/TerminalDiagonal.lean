import MatrixCompletion.ReferenceDrift
import MatrixCompletion.DegreeTwoEntries

/-! # The off-tangent output of the centered sampling operator -/

namespace MatrixCompletion.Online
open SampleReuse LocalIsometryProof
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ N r : ℕ} {M : Mat n₁ n₂}

open private perpMap from MatrixCompletion.ReferenceDrift

def terminalOutput (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) : Mat n₁ n₂ →ₗ[ℝ] Mat n₁ n₂ :=
  (perpMap S).comp ((sampleMap p Ω)-LinearMap.id)

end
end MatrixCompletion.Online
