import Mathlib.Analysis.SpecialFunctions.Log.Base
import MatrixCompletion.RecordedFiberEnergy

/-! # Symmetry of the frame Gram matrix -/

namespace MatrixCompletion.Online
open LocalIsometryProof SampleReuse
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

open private frameGram from MatrixCompletion.RecordedFiberEnergy

private theorem symmetricGram {n k : ℕ} (U : Mat n k) (i j : Fin n) :
    frameGram U i j = frameGram U j i := by simp [frameGram,Matrix.mul_apply,mul_comm]

end
end MatrixCompletion.Online
