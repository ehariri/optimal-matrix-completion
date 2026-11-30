import MatrixCompletion.DirectMomentTrace
import MatrixCompletion.DirectMomentGeometry
import MatrixCompletion.TerminalSingleRepeatTraceScale
import MatrixCompletion.BernoulliTails

/-! # Dyadic norm moments of full, original-mask certificate degrees -/
namespace MatrixCompletion.Online.Register.DirectMoment
open Matrix Register SampleReuse
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {m n q r : ℕ} {M : Mat m n}

/-- At threshold 4⁻ʲ the failure probability of degree j decays as 16⁻ʲ. -/
theorem fullPower_tail_at_rate (S : CompactSVD M r) {μ p : ℝ}
    (h₁ : 0 < m) (h₂ : 0 < n) (hr : 0 < r) (hμ : 1 ≤ μ) (hi : Incoherent S μ)
    (hp : 0 < p) (hp₁ : p ≤ 1)
    (rate : 274877906944*μ*r*Real.log ((m:ℝ)+n)/(min m n:ℕ) ≤ p)
    (length : ((q+1:ℕ):ℝ) ≤ Real.log ((m:ℝ)+n)) :
    eventProbability p (fun Ω => (1/4:ℝ)^(q+1) <
      ‖terminalOutput S p Ω (((terminalTangentError S p Ω)^q) (tangentSign S)).val‖) ≤
      (1/16:ℝ)^(q+1)*((m:ℝ)+n)⁻¹^9 := by
  let D := (m:ℝ)+n
  obtain ⟨hd, _, lp, small, nr, _, _⟩ := direct_rate_geometry h₁ h₂ hr hμ hp hp₁ rate
  have mu : 0 ≤ μ := by linarith
  obtain ⟨l, mom⟩ := dyadic_chaos_moment (rawCoeff S q) id hp hp₁ lp.le (by positivity) hd
    (Nat.succ_pos q) length nr (raw_contraction S lp.le small
      (fun i => (hi.1 i).trans (le_add_of_nonneg_right (by positivity)))
      (fun j => (hi.2 j).trans (le_add_of_nonneg_left (by positivity))) q)
  have dim : (n:ℝ)*D⁻¹^10 ≤ D⁻¹^9 := by
    have dp : 0 < D := by linarith
    calc (n:ℝ)*D⁻¹^10 ≤ D*D⁻¹^10 := by gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg m)
      _ = D⁻¹^9 := by field_simp
  let z := (1/4:ℝ)^(q+1)
  have radius : (3:ℝ)^q*(1/64)^(q+1) ≤ z*z := by
    have four : (3:ℝ)^q ≤ 4^(q+1) := (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (Nat.le_succ q))
    exact (mul_le_mul_of_nonneg_right four (by positivity)).trans_eq (by dsimp [z]; rw [← mul_pow, ← mul_pow]; norm_num)
  apply tail_of_moment hp.le hp₁ (by dsimp [z]; positivity : 0 < z) (s:=2*2^l)
    (fun Ω => norm_nonneg (rawDegree S p q Ω)) (fun Ω h => by
      rw [fullPower_eq S hp] at h; exact h.le.trans (perp_norm_le S _))
  have smallPower : z^(2*2^l) ≤ (1/16:ℝ)^(q+1) := by
    have hs : 2 ≤ 2*2^l := by have := Nat.one_le_two_pow (n:=l); omega
    calc z^(2*2^l) ≤ z^2 := pow_le_pow_of_le_one (show 0 ≤ z by dsimp [z]; positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)) hs
      _ = _ := by dsimp [z]; rw [sq, ← mul_pow]; norm_num
  refine mom.trans ((mul_le_mul dim (pow_le_pow_left₀ (by positivity) radius _) (by positivity) (by positivity)).trans ?_)
  rw [mul_pow, ← mul_assoc]
  rw [mul_comm ((1/16:ℝ)^(q+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left smallPower (by positivity)) (by positivity)

end
end MatrixCompletion.Online.Register.DirectMoment
