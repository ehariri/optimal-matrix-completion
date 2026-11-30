import MatrixCompletion.TerminalSingleRepeatTraceMatrix

/-! # Trace contraction bound for partitions without singleton blocks -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ N d : ℕ} {γ : Type*} [Fintype γ]
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂

def ContractionTest {m n : ℕ} (k d : ℕ) (C : γ → Mat m n) (sites : γ → Fin d → E) (L K : ℝ) :=
  ∀ P : Finpartition (Finset.univ : Finset (Fin (k*(2*d)))), (∀ B ∈ P.parts, 2 ≤ B.card) →
    |partitionContraction (traceWord C) (traceSite sites) P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)

end
end MatrixCompletion.Online.Register
