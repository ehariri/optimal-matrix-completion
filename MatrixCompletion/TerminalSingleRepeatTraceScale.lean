import MatrixCompletion.TerminalSingleRepeatTraceReveal
import MatrixCompletion.SparseFluctuations
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Dyadic trace order at the original single-log sampling scale -/
namespace MatrixCompletion.Online.Register
open Matrix SampleReuse
open scoped BigOperators Classical MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ m n d : ℕ} {γ : Type*} [Fintype γ]
local notation "E" => Entry n₁ n₂

private theorem norm_pow_le_trace (X : Mat m n) (l : ℕ) :
    ‖X‖^(2*2^l) ≤ ((X.transpose*X)^(2^l)).trace := by
  let G := X.transpose*X
  have pos : G.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self X
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (pos.pow (2^l)).nonneg
  have op : ‖B‖ ≤ frobeniusNorm B := (operatorNormLE_iff_l2_norm ..).mp
    (Fluctuations.operatorNormLE_of_energy (Real.sqrt_nonneg _) le_rfl)
  have bound : ‖G^(2^l)‖ ≤ (G^(2^l)).trace := by
    rw [hB]; change ‖Bᴴ*B‖ ≤ (Bᴴ*B).trace
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]
    exact (pow_le_pow_left₀ (norm_nonneg _) op 2).trans_eq (frobeniusNorm_sq B)
  have sqn : ‖G‖ = ‖X‖^2 := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial, sq] using Matrix.l2_opNorm_conjTranspose_mul_self X
  simpa only [IsSelfAdjoint.norm_pow_two_pow (show IsSelfAdjoint G from pos.1), sqn, ← pow_mul] using bound

theorem dyadic_chaos_moment (A : γ → Mat m n) (sites : γ → Fin d → E) {p L Z D : ℝ}
    (hp : 0 < p) (hp₁ : p ≤ 1) (ln : 0 ≤ L) (zn : 0 ≤ Z) (hd : 1 < D)
    (pos : 0 < d) (length : (d : ℝ) ≤ Real.log D) (rate : L/p*Real.log D ≤ 1/137438953472)
    (contract : ∀ k, ContractionTest k d A sites L (n*Z^(2*k))) :
    ∃ l : ℕ, (∑ Ω, bernoulliWeight p Ω * ‖matrixChaos p A sites Ω‖^(2*2^l)) ≤
      n * D⁻¹^10 * (Z*(1/64:ℝ)^d)^(2*2^l) := by
  have dp : (0:ℝ) < d := by exact_mod_cast pos
  obtain ⟨t, lo, hi⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 4*Real.log D/d from (le_div_iff₀ dp).mpr (by linarith)) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ dp] at lo; rw [div_lt_iff₀ dp] at hi
  let l := t + 1; let k := 2^l; let s := k*(2*d)
  have size : (s:ℝ) = 2*((2:ℝ)^l*d) := by dsimp [s, k]; push_cast; ring
  have low : 8*Real.log D ≤ (s:ℝ) := by rw [size]; linarith only [hi]
  have width : 8*(s:ℝ)*(L/p) ≤ (1/256:ℝ)^2 := by
    have up : (2:ℝ)^l*d ≤ 8*Real.log D := by dsimp [l]; rw [pow_succ]; linarith only [lo]
    rw [size]; nlinarith only [rate, mul_le_mul_of_nonneg_right up (div_nonneg ln hp.le)]
  have traceBound := chaos_trace_moment p L (1/256) (n*Z^(2*k)) hp hp₁ ln (by norm_num)
    (by norm_num) (by positivity) k width A sites (contract k)
  refine ⟨l, (Finset.sum_le_sum fun Ω _ => mul_le_mul_of_nonneg_left
    (norm_pow_le_trace (matrixChaos p A sites Ω) l) (bernoulliWeight_nonneg hp.le hp₁ Ω)).trans (traceBound.trans ?_)⟩
  have cut : (1/4:ℝ)^s ≤ D⁻¹^10 := by
    have log4 : 5/4 ≤ Real.log 4 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num; linarith only [Real.log_two_gt_d9]
    rw [show (1/4:ℝ)^s = Real.exp (-(s*Real.log 4)) by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow],
      inv_pow, ← Real.exp_log (by linarith : 0 < D), ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
    push_cast; nlinarith only [mul_le_mul low log4 (by norm_num) (Nat.cast_nonneg s)]
  calc _ = n * (1/4:ℝ)^s * (Z*(1/64:ℝ)^d)^(2*k) := by
        rw [show (1/256:ℝ) = (1/4)*(1/64) by norm_num, mul_pow, mul_pow, ← pow_mul, show d*(2*k) = k*(2*d) by ring]; ring
    _ ≤ _ := by gcongr

end
end MatrixCompletion.Online.Register
