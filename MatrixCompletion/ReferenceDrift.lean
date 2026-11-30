import MatrixCompletion.LocalIsometry

/-! # Leverage, operator norms and the perpendicular projection -/

namespace MatrixCompletion.Online
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

theorem operatorNormLE_iff_l2_norm (A : Mat n₁ n₂) (t : ℝ) :
    OperatorNormLE A t ↔ ‖A‖ ≤ t := by
  constructor
  · rintro ⟨ht, h⟩
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ ht fun x =>
      le_of_sq_le_sq ?_ (mul_nonneg ht (norm_nonneg _))
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h x
  · intro h
    refine ⟨(norm_nonneg A).trans h, fun x => ?_⟩
    have hb := (Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv (Fin n₂) ℝ).symm x)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) hb 2

private theorem complement_bound {n k : ℕ} (U : Mat n k) (hU : U.transpose * U = 1) :
    ‖1 - U * U.transpose‖ ≤ 1 := by
  let P := 1 - U * U.transpose
  have hsym : P.transpose = P := by simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
  have hid : P * P = P := by
    simp [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose U, hU]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsym, hid] at h
  nlinarith [norm_nonneg P]

def frameLeverage {n k : ℕ} (U : Mat n k) (i : Fin n) : ℝ := ∑ j, (U i j)^2

private def perpMap (S : CompactSVD M r) : Mat n₁ n₂ →ₗ[ℝ] Mat n₁ n₂ where
  toFun := tangentPerpProj S
  map_add' _ _ := by simp [Recht.tangentPerp_factor, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Recht.tangentPerp_factor, Matrix.mul_smul, Matrix.smul_mul]

def sampleMap (p : ℝ) (Ω : Sample n₁ n₂) : Mat n₁ n₂ →ₗ[ℝ] Mat n₁ n₂ where
  toFun := bernoulliSample p Ω
  map_add' _ _ := by ext i j; by_cases h : (i,j) ∈ Ω <;> simp [bernoulliSample, sampleProj, h, mul_add]
  map_smul' _ _ := by ext i j; by_cases h : (i,j) ∈ Ω <;> simp [bernoulliSample, sampleProj, h, mul_left_comm]

end
end MatrixCompletion.Online
