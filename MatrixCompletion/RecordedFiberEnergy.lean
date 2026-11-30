import MatrixCompletion.DegreeTwoEntries
import MatrixCompletion.ReferenceDrift

/-! # The tangent projection kernel and its linear prefix sum -/

namespace MatrixCompletion.Online
open LocalIsometryProof SampleReuse
open scoped BigOperators Matrix Classical
noncomputable section
variable {n₁ n₂ N r : ℕ} {M : Mat n₁ n₂}

private def frameGram {m k : ℕ} (U : Mat m k) := U * U.transpose

private def fiberKernel {m d k : ℕ} (U : Mat m k) (V : Mat d k)
    (x : Fin m) (z : Fin d) (a : Fin m) (b : Fin d) : ℝ :=
  frameGram U a x * (if z = b then 1 else 0) +
    (if a = x then 1 else 0) * frameGram V z b - frameGram U a x * frameGram V z b

private theorem kernel_formula (S : CompactSVD M r) (x a : Fin n₁) (z b : Fin n₂) :
    entryKernel S (x,z) (a,b) = fiberKernel S.U S.V x z a b := by
  let P := frameGram S.U
  let Q := frameGram S.V
  have cross : (P * Matrix.single x z (1 : ℝ) * Q) a b = P a x * Q z b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hy, zero_mul]
    · simp
  change (P * Matrix.single x z (1:ℝ) + Matrix.single x z (1:ℝ) * Q - P * Matrix.single x z (1:ℝ) * Q) a b =
    P a x * _ + _ * Q z b - P a x * Q z b
  simp only [Matrix.sub_apply, Matrix.add_apply, cross]
  by_cases hx : a = x <;> by_cases hz : z = b <;>
    simp [*, Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne, Ne.symm]

end
end MatrixCompletion.Online
