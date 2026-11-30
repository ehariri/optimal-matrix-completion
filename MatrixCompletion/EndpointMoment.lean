import MatrixCompletion.DirectEndpoint
import MatrixCompletion.DirectMomentGeometry
import MatrixCompletion.TerminalSingleRepeatTraceScale
import MatrixCompletion.BernoulliTails

/-! # Endpoint concentration for the tangent sampling operator by its trace moments -/
namespace MatrixCompletion.Online.Register

open Matrix LocalIsometryProof SampleReuse
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}
local notation "E" => Entry n₁ n₂

/-- The tangent sampling error has a degree-one trace moment bound.
The trace runs over the full ambient space of dimension n₁n₂. -/
theorem endpoint_moment_tail (S : CompactSVD M r) {μ p : ℝ}
    (h₁ : 0<n₁) (h₂ : 0<n₂) (hr : 0<r) (hμ : 1≤μ) (inc : Incoherent S μ)
    (hp : 0<p) (hp₁ : p≤1)
    (rate : 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)/(min n₁ n₂ : ℕ) ≤ p) :
    eventProbability p (fun Ω => ¬OperatorNormLE (centeredSum S p Ω) (1/16)) ≤
      (1/2:ℝ)*((n₁:ℝ)+n₂)⁻¹^3 := by
  let D := (n₁:ℝ)+n₂
  obtain ⟨hd, lg, lp, _, small, _, _⟩ := direct_rate_geometry h₁ h₂ hr hμ hp hp₁ rate
  let B (v : Fin 1 → E) := entryOuter S (v 0)
  have eqChaos (Ω : Sample n₁ n₂) : centeredSum S p Ω = matrixChaos p B id Ω := by
    simp only [centeredSum, matrixChaos, Fin.prod_univ_one, id_eq, B]
    exact ((Equiv.funUnique (Fin 1) E).sum_comp (fun e => prefixDraw p Ω e • entryOuter S e)).symm
  obtain ⟨l, moment⟩ := dyadic_chaos_moment B id hp hp₁ lp.le zero_le_one hd
    (by decide) (by norm_num; linarith only [lg]) small
    (fun k => by simpa only [one_pow, mul_one, B] using
      DirectMoment.endpoint_cycle_contraction S (by linarith) inc k)
  have failure : ((n₁*n₂ : ℕ) : ℝ)*D⁻¹^10 ≤ (1/2)*D⁻¹^3 := by
    have dim : ((n₁*n₂ : ℕ) : ℝ) ≤ D^2 := by dsimp [D]; push_cast; nlinarith
    have two : (2:ℝ) ≤ D^5 := (show (2:ℝ) ≤ D by dsimp [D]; exact_mod_cast (by omega : 2 ≤ n₁+n₂)).trans
      (le_self_pow₀ hd.le (by decide))
    have dpos : 0 < D := by dsimp [D]; positivity
    exact (mul_le_mul_of_nonneg_right dim (by positivity)).trans
      (by field_simp; nlinarith only [two, pow_pos dpos 2])
  apply tail_of_moment hp.le hp₁ (by norm_num : (0:ℝ)<1/64) (s:=2*2^l)
    (fun Ω => norm_nonneg (centeredSum S p Ω)) (fun Ω h => le_trans (by norm_num : (1/64:ℝ) ≤ 1/16)
      (le_of_not_ge fun hh => h ((operatorNormLE_iff_l2_norm ..).mpr hh)))
  simp_rw [eqChaos]
  simpa only [one_mul, pow_one] using moment.trans (mul_le_mul_of_nonneg_right failure (by positivity))

end
end MatrixCompletion.Online.Register
