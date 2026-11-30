import MatrixCompletion.TerminalFiveJumps

/-! # Signed path expansion of the terminal tangent error -/
namespace MatrixCompletion.Online
open SampleReuse
open scoped BigOperators Classical
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}
local notation "E" => Entry n₁ n₂
open private prefix_normal_coordinate from MatrixCompletion.DegreeTwoEntries

def directPathCoeff (S : CompactSVD M r) : (q : ℕ) → E → (Fin q → E) → ℝ
  | 0, e, _ => (tangentSign S).val e.1 e.2
  | q+1, e, w => -(entryKernel S e (w 0)) * directPathCoeff S q (w 0) (Fin.tail w)

private theorem sum_paths {q : ℕ} (v : (Fin (q+1) → E) → ℝ) :
    ∑ w, v w = ∑ g, ∑ t : Fin q → E, v (Fin.cons g t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (q+1) => E)).sum_comp v, Fintype.sum_prod_type]; rfl

private theorem path_chain (S : CompactSVD M r) {p : ℝ} (hp : 0 < p)
    (Q : Sample n₁ n₂) (q : ℕ) (e : E) :
    (((terminalTangentError S p Q)^q) (tangentSign S)).val e.1 e.2 =
      ∑ w, directPathCoeff S q e w * ∏ j, prefixDraw p Q (w j) := by
  induction q generalizing e with
  | zero => simp [directPathCoeff]
  | succ q ih =>
    let V := ((terminalTangentError S p Q)^q) (tangentSign S)
    have h := prefix_normal_coordinate S hp Q V e
    have step : ((terminalTangentError S p Q)^(q+1)) (tangentSign S) = -(normalOperator S p Q V - V) := by
      rw [pow_succ', Module.End.mul_apply]; change V - normalOperator S p Q V = _; abel
    rw [step, Submodule.coe_neg, Matrix.neg_apply, h, ← Finset.sum_neg_distrib, sum_paths]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show V.val g.1 g.2 = _ from ih g]
    simp only [directPathCoeff, Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ, Fin.cons_succ, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

end
end MatrixCompletion.Online
