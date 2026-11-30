import MatrixCompletion.DirectMomentDegree

/-! # Concentration of the full certificate at logarithmic truncation depth -/
namespace MatrixCompletion.Online.Register
open SampleReuse DirectMoment
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

open private perpMap from MatrixCompletion.ReferenceDrift

/-- The cutoff polynomial is the sum of the full physical powers, on each mask. -/
private theorem polynomial_full_sum (S : CompactSVD M r) (p : ℝ) (m : ℕ) (Ω : Sample n₁ n₂) :
    polynomialValue S p m Ω = ∑ q ∈ Finset.range m, terminalOutput S p Ω
      (((terminalTangentError S p Ω)^q) (tangentSign S)).val := by
  let T := (terminalOutput S p Ω).comp (tangentSpace S).subtype
  have eqn : polynomialValue S p m Ω = T (prefixPolynomial S p Ω m) := by
    let z := prefixPolynomial S p Ω m
    change perpMap S (bernoulliSample p Ω z.val) = perpMap S (bernoulliSample p Ω z.val - z.val)
    rw [map_sub, show perpMap S z.val = 0 from sub_eq_zero.mpr z.property.symm, sub_zero]
  rw [eqn, prefixPolynomial_eq_sum, map_sum]; rfl

private theorem geometric_budget (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (small : x < 1) :
    ∑ q ∈ Finset.range m, x^(q+1) ≤ x/(1-x) := by
  simp_rw [pow_succ']; rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr small), mul_assoc, geom_sum_mul_neg]
  nlinarith [mul_nonneg hx (pow_nonneg hx m)]

/-- The whole finite certificate at depth floor(log₄(n₁+n₂)) has a
dimension-to-the-minus-nine failure probability. -/
theorem cutoff_polynomial_tail (S : CompactSVD M r) {μ p : ℝ}
    (h₁ : 0<n₁) (h₂ : 0<n₂) (hr : 0<r) (hμ : 1≤μ) (hi : Incoherent S μ)
    (hp : 0<p) (hp₁ : p≤1)
    (rate : 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)/(min n₁ n₂ : ℕ) ≤ p) :
    eventProbability p (fun Ω => ¬OperatorNormLE (polynomialValue S p (Nat.log 4 (n₁+n₂)) Ω) (3/8)) ≤
      (1/15:ℝ)*((n₁:ℝ)+n₂)⁻¹^9 := by
  let m := Nat.log 4 (n₁+n₂); let D := (n₁:ℝ)+n₂
  have size : (m:ℝ) ≤ Real.log D := by
    have bound := Real.log_le_log (by positivity) (show (4:ℝ)^m ≤ D by
      dsimp [m, D]; exact_mod_cast Nat.pow_log_le_self 4 (by omega : n₁ + n₂ ≠ 0))
    rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at bound
    norm_num only [Nat.cast_ofNat] at bound
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.log_two_gt_d9])).trans bound
  let F q (Ω : Sample n₁ n₂) := terminalOutput S p Ω (((terminalTangentError S p Ω)^q) (tangentSign S)).val
  let bad q Ω := (1/4:ℝ)^(q+1) < ‖F q Ω‖
  refine (tail_of_union (Finset.range m) bad hp.le hp₁ ?_).trans ?_
  · intro Ω large
    by_contra! good
    apply large; rw [operatorNormLE_iff_l2_norm, polynomial_full_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q hq => le_of_not_gt (good q hq)).trans ?_)
    exact (geometric_budget m (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans (by norm_num)
  · calc _ ≤ ∑ q ∈ Finset.range m, (1/16:ℝ)^(q+1)*D⁻¹^9 := Finset.sum_le_sum fun q hq =>
          fullPower_tail_at_rate S h₁ h₂ hr hμ hi hp hp₁ rate ((Nat.cast_le.mpr (Finset.mem_range.mp hq)).trans size)
      _ ≤ _ := by
        rw [← Finset.sum_mul]; gcongr
        exact (geometric_budget m (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)).trans (by norm_num)

end
end MatrixCompletion.Online.Register
