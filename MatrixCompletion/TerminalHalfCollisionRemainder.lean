import MatrixCompletion.TerminalDiagonal

/-! # Terminal output as the perpendicular projection of centered draws -/

namespace MatrixCompletion.Online
open Matrix SampleReuse
open scoped BigOperators Classical
noncomputable section
variable {n₁ n₂ N r : ℕ} {M : Mat n₁ n₂}
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂
open private perpMap from MatrixCompletion.ReferenceDrift

private theorem terminal_output_draw {p : ℝ} (hp : 0<p) (S : CompactSVD M r) (Ω : Samp) (X : Mat n₁ n₂) :
    terminalOutput S p Ω X = perpMap S (fun a b => prefixDraw p Ω (a,b)*X a b) := by
  apply congrArg (perpMap S)
  ext a b
  change bernoulliSample p Ω X a b-X a b=_
  by_cases h : (a,b)∈Ω <;> simp [prefixDraw,bernoulliSample,sampleProj,h,hp.ne'] <;> field_simp <;> ring

end
end MatrixCompletion.Online
