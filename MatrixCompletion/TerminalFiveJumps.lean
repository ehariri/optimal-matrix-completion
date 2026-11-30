import MatrixCompletion.TerminalMoments
import MatrixCompletion.PolynomialDrift

/-! # The centered terminal sampling operator on the tangent space -/

namespace MatrixCompletion.Online
open SampleReuse LocalIsometryProof
open scoped Matrix BigOperators Matrix.Norms.L2Operator Classical
noncomputable section
variable {n₁ n₂ N r : ℕ} {M : Mat n₁ n₂}

/-- Centered terminal tangent operator. Its powers generate the full coordinate chains. -/
def terminalTangentError (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) : Module.End ℝ (tangentSpace S) :=
  LinearMap.id - normalOperator S p Ω

end
end MatrixCompletion.Online
