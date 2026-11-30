import MatrixCompletion.TerminalMoments
import Mathlib.Data.Nat.Choose.Bounds

/-! # Cumulants of the centered Bernoulli draw for physical trace contractions -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section

def drawCumulant (p : ℝ) (n : ℕ) : ℝ :=
  drawMoment p (n+1) - ∑ i : Fin n, (n.choose i.val : ℝ) * drawCumulant p i.val * drawMoment p (n - i.val)
termination_by n

theorem drawCumulant_one {p : ℝ} (hp : 0 < p) : drawCumulant p 0 = 0 := by
  rw [drawCumulant]; simp [drawMoment]; field_simp; ring

private theorem moment_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) : ∀ n, |drawMoment p n| ≤ (p⁻¹)^(n-1)
  | 0 => by simp [drawMoment]
  | 1 => by simp only [drawMoment, pow_one, Nat.sub_self, pow_zero]; rw [show (1-p)*(-1)+p*((1-p)/p)=0 by field_simp; ring]; simp
  | n+2 => by
    have h₀ := sub_nonneg.mpr hp₁
    have inv1 : 1 ≤ (p⁻¹)^n := one_le_pow₀ ((one_le_inv₀ hp).mpr hp₁)
    have ratio : (1-p)/p ≤ p⁻¹ := by rw [← one_div]; gcongr; linarith
    calc |drawMoment p (n+2)| ≤ |(1-p)*(-1:ℝ)^(n+2)| + |p*((1-p)/p)^(n+2)| := abs_add_le ..
      _ = (1-p) + (1-p)*((1-p)/p)^(n+1) := by
          rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg h₀, abs_of_pos hp, abs_of_nonneg (div_nonneg h₀ hp.le), pow_succ']; field_simp
      _ ≤ p*(p⁻¹)^(n+1) + (1-p)*(p⁻¹)^(n+1) := by
          gcongr; rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]; linarith
      _ = (p⁻¹)^(n+1) := by ring

theorem drawCumulant_abs {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (n : ℕ) :
    |drawCumulant p n| ≤ (n.factorial : ℝ) * (2 * p⁻¹)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [drawCumulant]; apply (abs_sub _ _).trans
    have inv1 := (one_le_inv₀ hp).mpr hp₁
    have geo : (∑ i : Fin n, (2:ℝ)^i.val) = 2^n - 1 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]; ring
    have hsum : |∑ i : Fin n, (n.choose i.val : ℝ) * drawCumulant p i.val * drawMoment p (n - i.val)| ≤
        (n.factorial : ℝ) * (p⁻¹)^n * (2^n - 1) := by
      rw [← geo, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
      have fact : (n.choose i.val : ℝ) * i.val.factorial ≤ n.factorial := by
        exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.factorial_pos (n - i.val))).trans_eq
          (Nat.choose_mul_factorial_mul_factorial i.isLt.le)
      have mom : |drawMoment p (n - i.val)| ≤ (p⁻¹)^(n - i.val) :=
        (moment_le hp hp₁ (n - i.val)).trans (pow_le_pow_right₀ inv1 (Nat.sub_le ..))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc _ ≤ (n.choose i.val : ℝ) * (i.val.factorial * (2 * p⁻¹)^i.val) * (p⁻¹)^(n - i.val) := by gcongr; exact ih i.val i.isLt
        _ = ((n.choose i.val : ℝ) * i.val.factorial) * (2:ℝ)^i.val * ((p⁻¹)^i.val * (p⁻¹)^(n - i.val)) := by rw [mul_pow]; ring
        _ ≤ (n.factorial : ℝ) * (2:ℝ)^i.val * (p⁻¹)^n := by rw [← pow_add, Nat.add_sub_of_le i.isLt.le]; gcongr
        _ = _ := by ring
    have head : |drawMoment p (n+1)| ≤ (n.factorial : ℝ) * (p⁻¹)^n := by
      simpa using (moment_le hp hp₁ (n+1)).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos n))
    rw [mul_pow]; linarith

theorem drawMoment_cumulant (p : ℝ) (n : ℕ) :
    drawMoment p (n+1) = ∑ j : Fin (n+1), (n.choose j.val : ℝ) * drawCumulant p j.val * drawMoment p (n - j.val) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    show drawMoment p 0 = 1 by simp [drawMoment], mul_one]
  rw [drawCumulant.eq_1 p n]; ring

end
end MatrixCompletion.Online.Register
