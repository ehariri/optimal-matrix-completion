import MatrixCompletion.DirectMomentGeometry
import MatrixCompletion.DirectMomentWord

/-! # Direct recovery with the finite polynomial certificate -/

namespace MatrixCompletion.Online
open SampleReuse LocalIsometryProof CandesRecht
open scoped BigOperators Matrix.Norms.Frobenius
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

open private sign_norm from MatrixCompletion.InverseEntryJumps
open private perp_idem perp_selfAdjoint from MatrixCompletion.Foundations

private theorem frob_eq (Z : Mat n₁ n₂) : frobeniusNorm Z = ‖Z‖ := by
  simp [Matrix.frobenius_norm_def, frobeniusNorm, frobeniusInner, Real.sqrt_eq_rpow, sq]

private theorem sample_bound (p : ℝ) (hp : 0 < p) (Ω : Sample n₁ n₂) (N : Mat n₁ n₂) :
    ‖bernoulliSample p Ω N‖ ≤ p⁻¹ * ‖N‖ := by
  rw [bernoulliSample, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
  rw [← frob_eq, ← frob_eq, frobeniusNorm, frobeniusNorm]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    by_cases h : (i,j) ∈ Ω <;> simp [sampleProj, h, mul_self_nonneg]

private theorem frob_le_nuclear (Z : Mat n₁ n₂) : ‖Z‖ ≤ nuclearNorm Z := by
  rw [← frob_eq]
  rcases (Real.sqrt_nonneg (frobeniusInner Z Z)).eq_or_lt with h | h
  · rw [show frobeniusNorm Z = 0 from h.symm]
    simpa [frobeniusInner] using pairing_le_nuclearNorm (operatorNormLE_zero zero_le_one) Z
  · change 0 < frobeniusNorm Z at h
    have hop := Online.Fluctuations.operatorNormLE_of_energy (A := Z) h.le (le_refl _)
    have hp := pairing_le_of_bound hop h Z
    rw [← frobeniusNorm_sq, pow_two] at hp
    exact le_of_mul_le_mul_left hp h

/-- Feasibility bounds the tangent perturbation in terms of its normal component. -/
private theorem feasible_tangent (S : CompactSVD M r) {p : ℝ} (hp : 0<p) (Ω : Sample n₁ n₂)
    (he : OperatorNormLE (centeredSum S p Ω) (1/16)) {H : Mat n₁ n₂} (hobs : sampleProj Ω H = 0) :
    ‖tangentProj S H‖ ≤ 2*p⁻¹*‖tangentPerpProj S H‖ := by
  let T := tangentProj S H
  let N := tangentPerpProj S H
  let P := tangentProjectionHom S
  let R := sampleMap p Ω
  have cancel : R N = -R T := by
    change R (H - T) = _; rw [map_sub, show R H = 0 by simp [R, sampleMap, bernoulliSample,hobs], zero_sub]
  have close := tangentError_le_of_centeredSum S hp Ω he T
  rw [show tangentProj S T = T from tangentProj_idem S H] at close
  change frobeniusNorm (P (R T) - tangentProj S T) ≤ _ at close
  rw [show tangentProj S T = T from tangentProj_idem S H, frob_eq, frob_eq, norm_sub_rev] at close
  have amp := (tangentProj_contraction S (R N)).trans (by
    simpa [frob_eq] using sample_bound p hp Ω N)
  change frobeniusNorm (P (R N)) ≤ _ at amp
  rw [cancel, map_neg, frob_eq, norm_neg] at amp
  have tri := norm_sub_norm_le T (P (R T))
  change ‖T‖ ≤ 2*p⁻¹*‖N‖
  linarith [mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg N)]

/-- The two concentration estimates give unique recovery directly on the finite certificate. -/
theorem recovery_of_cutoff_at_rate (S : CompactSVD M r)
    {μ p : ℝ} (h₁ : 0<n₁) (h₂ : 0<n₂) (hr : 0<r) (hμ : 1≤μ) (hp : 0<p)
    (hp₁ : p≤1) (hrate : 274877906944*μ*r*Real.log ((n₁:ℝ)+n₂)/(min n₁ n₂:ℕ)≤p)
    (Ω : Sample n₁ n₂) (he : OperatorNormLE (centeredSum S p Ω) (1/16))
    (hq : OperatorNormLE (polynomialValue S p (Nat.log 4 (n₁+n₂)) Ω) (3/8)) :
    UniqueRecovery Ω M := by
  let k := Nat.log 4 (n₁+n₂)
  let A := normalOperator S p Ω
  let e (j : ℕ) := tangentSign S - A (prefixPolynomial S p Ω j)
  have decay (j : ℕ) : ‖(e j).val‖ ≤ (1/16:ℝ)^j * Real.sqrt r := by
    induction j with
    | zero => simp [e,prefixPolynomial, ← frob_eq, sign_norm]
    | succ j ih =>
      have step : e (j+1) = e j - A (e j) := by
        simp only [e,prefixPolynomial,map_add,map_sub]; dsimp [A]; abel
      have h := tangentError_le_of_centeredSum S hp Ω he (e j).val
      have proj : tangentProj S (e j).val = (e j).val := (e j).property
      simp only [proj, tangentError, frob_eq] at h
      rw [step,pow_succ',mul_assoc]
      change ‖(e j).val - (A (e j)).val‖ ≤ _
      rw [norm_sub_rev]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  obtain ⟨_, _, _, _, _, hsize, hrank⟩ := Register.direct_rate_geometry h₁ h₂ hr hμ hp hp₁ hrate
  have hd : Real.sqrt r / p ≤ 4 * (4:ℝ)^k := hrank.trans (by
    simpa [pow_succ'] using (Nat.cast_le (α := ℝ)).mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n₁ + n₂)).le)
  have hk : (64:ℝ) ≤ (4:ℝ)^k := (by norm_num : (64:ℝ) ≤ 4^3).trans (pow_le_pow_right₀ (by norm_num) hsize)
  have hc : ((1/16:ℝ)^k * (4:ℝ)^k) * (4:ℝ)^k = 1 := by rw [←mul_pow,←mul_pow]; norm_num
  have scale : ‖(e k).val‖ * (2*p⁻¹) ≤ 1/8 := by
    have hb : 16 * (Real.sqrt r * p⁻¹) ≤ (4:ℝ)^k * (4:ℝ)^k := by
      rw [← div_eq_mul_inv]; nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ (4:ℝ)^k by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (1/16:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_right (decay k) (inv_nonneg.mpr hp.le)]
  intro X hagree hdiff
  let H := X - M
  let N := tangentPerpProj S H
  let Y := bernoulliSample p Ω (prefixPolynomial S p Ω k).val
  have hobs : sampleProj Ω H = 0 := Matrix.ext fun i j => by simpa [sampleProj, H, sub_eq_zero] using hagree (i,j)
  have ht := feasible_tangent S hp Ω he hobs
  have nz : N ≠ 0 := by
    intro hn
    rw [show tangentPerpProj S H = 0 from hn, norm_zero, mul_zero, norm_le_zero_iff] at ht
    exact hdiff (sub_eq_zero.mp (by simpa [N,tangentPerpProj,ht] using hn : H = 0))
  have hy : frobeniusInner Y H = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    by_cases h : (i,j) ∈ Ω <;> simp [Y,bernoulliSample,sampleProj,h,H,hagree (i,j)]
  have normal := pairing_le_of_bound hq (by norm_num) N
  change frobeniusInner (tangentPerpProj S Y) (tangentPerpProj S H) ≤ _ at normal
  rw [← perp_selfAdjoint,perp_idem] at normal
  have pair := (abs_frobeniusInner_le (e k).val (tangentProj S H)).trans
    (mul_le_mul_of_nonneg_left (by simpa [frob_eq] using ht) (Real.sqrt_nonneg _))
  rw [← tangentProj_selfAdjoint,show tangentProj S (e k).val = (e k).val from (e k).property,frob_eq] at pair
  have bound := mul_le_mul_of_nonneg_right scale (norm_nonneg N)
  have pair_lo := (abs_le.mp pair).1
  change frobeniusInner (S.U*S.V.transpose - tangentProj S Y) H ≥ -(‖(e k).val‖*(2*p⁻¹*‖N‖)) at pair_lo
  rw [← mul_assoc] at pair_lo
  simp only [tangentPerpProj, frobeniusInner, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at normal pair_lo hy
  have lower := nuclearNorm_add_lower S H
  rw [show M+H=X by dsimp [H]; abel] at lower
  change nuclearNorm M + (∑ i, ∑ j, (S.U*S.V.transpose) i j * H i j) + nuclearNorm N ≤ _ at lower
  linarith only [lower,normal,pair_lo,bound,hy,frob_le_nuclear N,norm_pos_iff.mpr nz]

end
end MatrixCompletion.Online
