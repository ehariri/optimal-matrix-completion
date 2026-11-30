import MatrixCompletion.InverseEntryJumps

/-! # Signed draws and the entry kernel of the normal operator -/

namespace MatrixCompletion.Online
open SampleReuse LocalIsometryProof
open scoped Matrix BigOperators Classical
noncomputable section
variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

def prefixDraw (p : ℝ) (Ω : Sample n₁ n₂) (e : Entry n₁ n₂) : ℝ :=
  ((if e ∈ Ω then 1 else 0 : ℝ) - p) / p

def entryKernel (S : CompactSVD M r) (f e : Entry n₁ n₂) : ℝ :=
  projectedEntry S f e.1 e.2

private theorem prefix_normal_coordinate (S : CompactSVD M r) {p : ℝ} (hp : 0 < p)
    (Ω : Sample n₁ n₂) (Z : tangentSpace S) (f : Entry n₁ n₂) :
    (normalOperator S p Ω Z - Z).val f.1 f.2 = ∑ e,
      prefixDraw p Ω e * (entryKernel S f e * Z.val e.1 e.2) := by
  change tangentProj S (bernoulliSample p Ω Z.val) f.1 f.2 - Z.val f.1 f.2 = _
  rw [← projectedEntry_pairing, show Z.val f.1 f.2 = frobeniusInner (projectedEntry S f) Z.val from
    ((projectedEntry_pairing S f.1 f.2 Z.val).trans (by rw [show tangentProj S Z.val = Z.val from Z.property])).symm]
  simp only [frobeniusInner, ← Finset.sum_sub_distrib, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [bernoulliSample, sampleProj, Matrix.smul_apply, smul_eq_mul, Prod.mk.eta, prefixDraw, entryKernel, projectedEntry]
  by_cases hm : e ∈ Ω <;> simp [hm] <;> field_simp

end
end MatrixCompletion.Online
