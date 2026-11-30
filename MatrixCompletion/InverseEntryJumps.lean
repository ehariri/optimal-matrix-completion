import MatrixCompletion.SparseFluctuations

/-! # Richardson iteration for the finite polynomial certificate -/

namespace MatrixCompletion.Online
open SampleReuse
open scoped Matrix BigOperators
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

def prefixPolynomial (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) : ℕ → tangentSpace S
  | 0 => 0
  | m+1 => let y := prefixPolynomial S p Ω m; tangentSign S + (y - normalOperator S p Ω y)

private theorem sign_norm (S : CompactSVD M r) :
    frobeniusNorm (tangentSign S).val = Real.sqrt r := by
  refine congrArg Real.sqrt ?_
  change (∑ i, ∑ j, (S.U * S.V.transpose) i j * (S.U * S.V.transpose) i j) = _
  simp_rw [← sq, Chen.sign_row_energy S]; rw [Finset.sum_comm]
  have hc (k : Fin r) : ∑ i, S.U i k ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrFun (congrFun S.orthU k) k
  simp [hc]

theorem prefixPolynomial_eq_sum (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) (m : ℕ) :
    let H := LinearMap.id (R := ℝ) (M := tangentSpace S) - normalOperator S p Ω
    prefixPolynomial S p Ω m = ∑ j ∈ Finset.range m, (H^j) (tangentSign S) := by
  intro H; induction m with
  | zero => simp [prefixPolynomial]
  | succ m ih =>
    change tangentSign S + H (prefixPolynomial S p Ω m) = _
    rw [ih, map_sum, Finset.sum_range_succ']
    simp only [pow_zero, Module.End.one_apply, pow_succ', Module.End.mul_apply]; abel

end
end MatrixCompletion.Online
