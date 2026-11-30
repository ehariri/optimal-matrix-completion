import MatrixCompletion.RankOne
import MatrixCompletion.RecoveryBounds

namespace MatrixCompletion.LocalIsometryProof
open scoped BigOperators Matrix
noncomputable section

variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

/-- The centered tangent sampling operator as a sum of rank-one matrices over the entries. -/
def centeredSum (S : CompactSVD M r) (p : ℝ) (Ω : Sample n₁ n₂) : Mat (n₁*n₂) (n₁*n₂) :=
  ∑ e : Entry n₁ n₂, (((if e ∈ Ω then 1 else 0 : ℝ) - p) / p) • entryOuter S e

theorem centeredSum_mulVec (S : CompactSVD M r) {p : ℝ} (hp : 0 < p) (Ω : Sample n₁ n₂)
    (Z : Mat n₁ n₂) :
    centeredSum S p Ω *ᵥ entryVector Z = entryVector (tangentError S p Ω (tangentProj S Z)) := by
  rw [centeredSum, Matrix.sum_mulVec, tangentError_rankOne_sum _ _ _ _ (tangentProj_idem S Z)]
  funext a
  simp only [entryVector, Finset.sum_apply, Matrix.sum_apply, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun e _ => ?_
  have hs : ((if e ∈ Ω then 1 else 0 : ℝ) - p) / p = (if e ∈ Ω then p⁻¹ else 0) - 1 := by
    by_cases h : e ∈ Ω <;> simp [h, div_eq_mul_inv, sub_mul, hp.ne']
  simp only [hs, Matrix.smul_mulVec, entryOuter_mulVec, projectedEntry, projectedEntry_pairing,
    tangentProj_idem, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, entryVector, mul_assoc]

theorem tangentError_le_of_centeredSum (S : CompactSVD M r) {p c : ℝ} (hp : 0 < p)
    (Ω : Sample n₁ n₂) (h : OperatorNormLE (centeredSum S p Ω) c) (Z : Mat n₁ n₂) :
    frobeniusNorm (tangentError S p Ω (tangentProj S Z)) ≤ c * frobeniusNorm Z := by
  have hZ := h.2 (entryVector Z)
  change (∑ a, ((centeredSum S p Ω *ᵥ entryVector Z) a)^2) ≤ c^2 * ∑ a, entryVector Z a ^ 2 at hZ
  rw [centeredSum_mulVec S hp, entryVector_energy, entryVector_energy, ← mul_pow] at hZ
  exact le_of_sq_le_sq hZ (mul_nonneg h.1 (Real.sqrt_nonneg _))

end
end MatrixCompletion.LocalIsometryProof
