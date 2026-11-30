import MatrixCompletion.MinimaxConstruction
import MatrixCompletion.MinimaxSigns

/-! # The square minimax lower bound for independent Bernoulli observations -/
namespace MatrixCompletion.Minimax
noncomputable section
open Finset Classical
open scoped BigOperators

private theorem miss_at_rate {n r : ℕ} {p μ : ℝ} (hn : 0 < n) (hr : 0 < r)
    (hμ : 1 ≤ μ) (hp : 0 ≤ p) (half : p ≤ 1/2)
    (rate : p ≤ μ*r*Real.log n/(16*n))
    (active : Finset (Fin n)) (cols : Fin n → Finset (Fin n))
    (many : n ≤ 2*active.card)
    (width : ∀ i ∈ active, ((cols i).card : ℝ) ≤ 4*n/(μ*r)) :
    1 - Real.exp (-(Real.sqrt n)/2) ≤ eventProbability p (Missed active cols) := by
  classical
  have nr : (0:ℝ) < n := by exact_mod_cast hn
  have mr : 0 < μ*r := by positivity
  have qpos : 0 < 1-p := by linarith
  have logq : -2*p ≤ Real.log (1-p) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos qpos)
    have inv : (1-p)⁻¹ ≤ 1+2*p := (inv_le_iff_one_le_mul₀ qpos).2
      (by nlinarith [mul_nonneg hp (show 0 ≤ 1-2*p by linarith)])
    linarith
  have ln := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have row (i) (hi : i ∈ active) : (Real.sqrt n)⁻¹ ≤ (1-p)^(cols i).card := by
    let k := (cols i).card
    have prod := mul_le_mul rate (width i hi) (by positivity) (by positivity)
    have cancel : μ*r*Real.log n/(16*n) * (4*n/(μ*r)) = Real.log n/4 := by
      field_simp; ring
    rw [cancel] at prod
    have ex : -(Real.log n / 2) ≤ (k:ℝ)*Real.log (1-p) := by
      have h := mul_le_mul_of_nonneg_left logq (show 0 ≤ (k:ℝ) by positivity)
      dsimp [k] at *; linarith
    have h := Real.exp_le_exp.mpr ex
    rwa [Real.exp_neg, ← Real.log_sqrt nr.le, Real.exp_log (Real.sqrt_pos.2 nr),
      Real.exp_nat_mul, Real.exp_log qpos] at h
  rw [missed_probability]
  apply sub_le_sub_left
  calc
    _ ≤ ∏ _i ∈ active, Real.exp (-(Real.sqrt n)⁻¹) := by
      apply prod_le_prod
      · intro i _; exact sub_nonneg.mpr (pow_le_one₀ qpos.le (by linarith))
      · intro i hi
        linarith [row i hi,Real.add_one_le_exp (-(Real.sqrt n)⁻¹)]
    _ = Real.exp ((active.card:ℝ)*(-(Real.sqrt n)⁻¹)) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have large : (n:ℝ) ≤ 2*(active.card:ℝ) := by exact_mod_cast many
      have hs := Real.sq_sqrt nr.le
      rw [mul_neg,← div_eq_mul_inv,neg_div,neg_le_neg_iff]
      apply (div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.2 nr)).2
      nlinarith

/-- Any randomized decoder has a fixed, exactly rank-r, μ-incoherent real input
with large failure probability. The existential matrix precedes the sampling in
`failureRisk`. Neither divisibility of the dimension nor integrality of μ is needed. -/
theorem square_minimax_lower_bound {n r : ℕ} {μ p : ℝ}
    (hr : 0 < r) (room : 4*r ≤ n) (hμ : 1 ≤ μ) (cap : μ*r ≤ n)
    (hp : 0 ≤ p) (half : p ≤ 1/2) (rate : p ≤ μ*r*Real.log n/(16*n))
    (A : Decoder n) :
    ∃ M : Mat n n, ∃ S : CompactSVD M r, Incoherent S μ ∧
      (1 - Real.exp (-(Real.sqrt n)/2))/2 ≤ failureRisk p A M := by
  obtain ⟨M,S,inc,I,C,many,nz,supp,width⟩ := hard_instance hr room hμ cap
  obtain ⟨X,T,hi,h⟩ := sign_minimax hp (by linarith) S inc I C nz supp A
  refine ⟨X,T,hi,le_trans ?_ h⟩
  exact div_le_div_of_nonneg_right (miss_at_rate (by omega) hr hμ hp half rate I C many width)
    (by norm_num)

end
end MatrixCompletion.Minimax
