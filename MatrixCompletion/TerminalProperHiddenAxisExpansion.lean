import MatrixCompletion.TerminalCollisionOperatorAxisWalk
import MatrixCompletion.DirectThreeInner
import MatrixCompletion.DirectMixedAdjacentKernel

/-! # Decomposing a signed physical path into two frame-coordinate walks -/
namespace MatrixCompletion.Online.VisibleSampling.HiddenAxis
open Matrix SampleReuse Register AxisRegister
open scoped BigOperators Classical
noncomputable section
variable {n₁ n₂ r q : ℕ} {M : Mat n₁ n₂} {ι : Type*}
local notation "E" => Entry n₁ n₂
open private axis other sgn proj kernel_exp from MatrixCompletion.DirectMixedAdjacentKernel

def rowMode (s : Fin q → Fin 3) := axis ∘ s
def colMode (s : Fin q → Fin 3) := other ∘ s
def modeSign (s : Fin q → Fin 3) := ∏ j,-sgn (s j)
theorem modeSign_abs (s : Fin q → Fin 3) : |modeSign s|=1 := by
  have each j : |sgn (s j)|=1 := by dsimp [sgn]; split <;> norm_num
  simp [modeSign,Finset.abs_prod,each]

/-- A frame walk keeps only active visits. Inactive edges identify their two coordinates. -/
private def walk {n : ℕ} (U : Mat n r) (z : Fin (q+1) → ι) (b : Fin q → Bool) (a : ι → Fin n) :=
  if respects z b a then frameRow U (a (z 0)) ((targets z b).map a) else 0

private theorem walk_step {n : ℕ} (U : Mat n r) (z : Fin (q+2) → ι) (b : Fin (q+1) → Bool) (a : ι → Fin n) :
    walk U z b a = proj U (b 0) (a (z 0)) (a (z 1)) • walk U (Fin.tail z) (Fin.tail b) a := by
  have valid : respects z b a ↔ (b 0=false → a (z 0)=a (z 1)) ∧ respects (Fin.tail z) (Fin.tail b) a := Fin.forall_fin_succ
  simp only [walk,valid,targets]
  by_cases h : respects (Fin.tail z) (Fin.tail b) a
  · cases b 0
    · by_cases eq : a (z 0)=a (z 1) <;> simp [h,eq,proj,Matrix.one_apply,Fin.tail]
    · simp [h,proj,frameRow,←vecMul_vecMul,vecMul_vecMulVec,smul_vecMul]; rfl
  · simp [h]

/-- Expand one tangent kernel at each step along the path. Its two selected
axis matrices advance the respective frame walks. -/
private theorem path_expansion (S : CompactSVD M r) (z : Fin (q+1) → ι) (a : ι → E) :
    directPathCoeff S q (a (z 0)) (Fin.tail (a ∘ z)) = ∑ s : Fin q → Fin 3, modeSign s *
      (walk S.U z (rowMode s) (Prod.fst ∘ a) ⬝ᵥ walk S.V z (colMode s) (Prod.snd ∘ a)) := by
  induction q with
  | zero =>
    simp [modeSign,walk,respects,targets,frameRow,directPathCoeff]
    rfl
  | succ q ih =>
    change -entryKernel S (a (z 0)) (a (z 1)) * directPathCoeff S q (a ((Fin.tail z) 0)) (Fin.tail (a ∘ Fin.tail z)) = _
    rw [kernel_exp,ih,← (Fin.consEquiv (fun _ : Fin (q+1) => Fin 3)).sum_comp, Fintype.sum_prod_type,
      ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro head _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro tail _
    rw [walk_step,walk_step]
    have tailMode (f : Fin 3 → Bool) : Fin.tail (fun x => f (Fin.cons (α:=fun _ : Fin (q+1) => Fin 3) head tail x)) = fun x => f (tail x) := by
      funext i; simp [Fin.tail]
    simp [modeSign, Fin.prod_univ_succ, rowMode, colMode, Function.comp_def, tailMode, smul_dotProduct,
      dotProduct_smul, Fin.consEquiv, smul_eq_mul]
    ring

end
end MatrixCompletion.Online.VisibleSampling.HiddenAxis
