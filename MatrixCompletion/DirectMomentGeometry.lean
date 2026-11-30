import MatrixCompletion.TerminalFiveJumps

/-! # Dimension and leverage estimates at the public sampling rate -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators

variable {n₁ n₂ r : ℕ}

theorem direct_rate_geometry {μ p : ℝ} (h₁ : 0<n₁) (h₂ : 0<n₂)
    (hr : 0<r) (hμ : 1≤μ) (hp : 0<p) (hp₁ : p≤1)
    (rate : 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)/(min n₁ n₂ : ℕ) ≤ p) :
    let D := (n₁:ℝ)+n₂
    let L := μ*r/n₁+μ*r/n₂
    1<D ∧ 5≤Real.log D ∧ 0<L ∧ L≤1 ∧ L/p*Real.log D ≤ 1/137438953472 ∧
      3 ≤ Nat.log 4 (n₁+n₂) ∧ Real.sqrt r / p ≤ D := by
  let D := (n₁:ℝ)+n₂; let L := μ*r/n₁+μ*r/n₂
  have mu : 0<μ := by linarith
  have hd : (2:ℝ)≤D := by dsimp [D]; exact_mod_cast (by omega : 2 ≤ n₁+n₂)
  have half : (1/2:ℝ)≤Real.log D := by
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hd, Real.log_two_gt_d9]
  have mn : 0 < ((min n₁ n₂ : ℕ):ℝ) := by exact_mod_cast (lt_min h₁ h₂)
  have cap := (div_le_iff₀ mn).mp rate
  have cap1 : 274877906944*μ*r*Real.log D ≤ (min n₁ n₂ : ℕ) := by
    nlinarith only [cap, mul_le_mul_of_nonneg_right hp₁ mn.le]
  have rank₁ : (1:ℝ)≤r := by exact_mod_cast hr
  have muRank : (1:ℝ)≤μ*r := one_le_mul_of_one_le_of_one_le hμ rank₁
  have md : ((min n₁ n₂:ℕ):ℝ)≤D := by dsimp [D]; exact_mod_cast (by omega : min n₁ n₂ ≤ n₁+n₂)
  have dim : (4096:ℝ)≤D := by
    nlinarith only [mul_le_mul muRank half (by norm_num : (0:ℝ)≤1/2) (by positivity), cap1, md]
  have lg := Real.log_le_log (by norm_num : (0:ℝ)<4096) dim
  rw [show (4096:ℝ)=2^12 by norm_num, Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have logD : 5≤Real.log D := by linarith only [lg, Real.log_two_gt_d9]
  have side (n : ℕ) (hn : min n₁ n₂ ≤ n) : μ*r/n ≤ μ*r/(min n₁ n₂ : ℕ) :=
    div_le_div_of_nonneg_left (by positivity) mn (by exact_mod_cast hn)
  have nr : L/p*Real.log D ≤ 1/137438953472 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    calc L*Real.log D ≤ (μ*r/(min n₁ n₂ : ℕ)+μ*r/(min n₁ n₂ : ℕ))*Real.log D :=
          mul_le_mul_of_nonneg_right (add_le_add (side _ (min_le_left ..)) (side _ (min_le_right ..))) (by linarith)
      _ = 1/137438953472*(274877906944*μ*r*Real.log D/(min n₁ n₂ : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rate (by norm_num)
  have lp : 0<L := by dsimp [L]; positivity
  have small : L≤1 := ((div_le_one hp).mp ((le_mul_of_one_le_right (div_nonneg lp.le hp.le)
    (by linarith only [logD])).trans (nr.trans (by norm_num)))).trans hp₁
  have hsize : 3 ≤ Nat.log 4 (n₁+n₂) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by
      have : (64:ℝ) ≤ (n₁:ℝ)+n₂ := by linarith only [dim]
      norm_num; exact_mod_cast this)
  have sq : Real.sqrt r ≤ (r:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hrank : Real.sqrt r / p ≤ D := by
    rw [div_le_iff₀ hp]
    have mag : (r:ℝ) ≤ μ*r := le_mul_of_one_le_left (by positivity) hμ
    nlinarith only [sq, cap, mul_le_mul mag half (by norm_num : (0:ℝ)≤1/2) (by positivity),
      mul_le_mul_of_nonneg_left md hp.le]
  exact ⟨by linarith only [hd], logD, lp, small, nr, hsize, hrank⟩

end MatrixCompletion.Online.Register
