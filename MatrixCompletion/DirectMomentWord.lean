import MatrixCompletion.DirectThreeInner
import MatrixCompletion.TerminalHalfCollisionRemainder
import MatrixCompletion.TerminalSingleRepeatTraceMatrix

/-! # The physical degree as a single original-mask matrix polynomial -/
namespace MatrixCompletion.Online.Register.DirectMoment
open Register SampleReuse Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {m n r : ℕ} {M : Mat m n}
local notation "E" => Entry m n
open private path_chain sum_paths from MatrixCompletion.DirectThreeInner
open private terminal_output_draw from MatrixCompletion.TerminalHalfCollisionRemainder
open private perpMap complement_bound from MatrixCompletion.ReferenceDrift

def rawCoeff (S : CompactSVD M r) (q : ℕ) (v : Fin (q+1) → E) : Mat m n :=
  fun i j => if v 0=(i,j) then directPathCoeff S q (v 0) (Fin.tail v) else 0

def rawDegree (S : CompactSVD M r) (p : ℝ) (q : ℕ) (Ω : Sample m n) :=
  matrixChaos p (rawCoeff S q) id Ω

theorem fullPower_eq (S : CompactSVD M r) {p : ℝ} (hp : 0<p) (q : ℕ) (Ω : Sample m n) :
    terminalOutput S p Ω (((terminalTangentError S p Ω)^q) (tangentSign S)).val =
      tangentPerpProj S (rawDegree S p q Ω) := by
  rw [terminal_output_draw hp]; apply congrArg (perpMap S); ext i j
  rw [path_chain S hp Ω q (i,j)]; symm
  unfold rawDegree matrixChaos
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum_paths]
  simp only [rawCoeff, id_eq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
    mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem perp_norm_le (S : CompactSVD M r) (X : Mat m n) : ‖tangentPerpProj S X‖ ≤ ‖X‖ := by
  rw [Recht.tangentPerp_factor]
  calc _ ≤ ‖(1-S.U*S.U.transpose)*X‖*‖1-S.V*S.V.transpose‖ := Matrix.l2_opNorm_mul ..
    _ ≤ (1*‖X‖)*1 := mul_le_mul ((Matrix.l2_opNorm_mul ..).trans
        (mul_le_mul_of_nonneg_right (complement_bound S.U S.orthU) (norm_nonneg _)))
        (complement_bound S.V S.orthV) (norm_nonneg _) (by positivity)
    _ = ‖X‖ := by simp

end
end MatrixCompletion.Online.Register.DirectMoment
