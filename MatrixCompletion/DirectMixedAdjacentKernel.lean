import MatrixCompletion.RowMajorBiasEnergy

/-! # Three-term expansion of the tangent kernel in the two frame coordinates -/
namespace MatrixCompletion.Online
open Matrix SampleReuse LocalIsometryProof
open scoped BigOperators Matrix.Norms.L2Operator Classical
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}
local notation "E" => Entry n₁ n₂
open private frameGram kernel_formula fiberKernel from MatrixCompletion.RecordedFiberEnergy
open private symmetricGram from MatrixCompletion.RowMajorBiasEnergy

private def axis (m : Fin 3) : Bool := m != 1
private def other (m : Fin 3) : Bool := m != 0
private def sgn (m : Fin 3) : ℝ := if m=2 then -1 else 1
private def proj {n k : ℕ} (U : Mat n k) (b : Bool) : Mat n n := if b then frameGram U else 1
private theorem kernel_exp (S : CompactSVD M r) (e a : E) :
    entryKernel S e a = ∑ s, sgn s*proj S.U (axis s) e.1 a.1 * proj S.V (other s) e.2 a.2 := by
  rcases e with ⟨i,j⟩; rcases a with ⟨x,y⟩
  rw [kernel_formula,Fin.sum_univ_three]
  simp [sgn,proj,axis,other,Matrix.one_apply,fiberKernel,symmetricGram S.U x i,eq_comm]; ring

end
end MatrixCompletion.Online
