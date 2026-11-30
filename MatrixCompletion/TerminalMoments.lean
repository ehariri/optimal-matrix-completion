import MatrixCompletion.TerminalDiagonal

/-! # Bernoulli moment rules for paths on one terminal mask -/

namespace MatrixCompletion.Online
open SampleReuse
open scoped BigOperators
noncomputable section
variable {n₁ n₂ : ℕ}

def drawMoment (p : ℝ) (k : ℕ) : ℝ := (1-p)*(-1:ℝ)^k + p*((1-p)/p)^k

theorem terminal_draw_moments {p : ℝ} (hp : 0 < p) (k : Entry n₁ n₂ → ℕ) :
    (∑ Ω : Sample n₁ n₂, bernoulliWeight p Ω * ∏ e, (prefixDraw p Ω e)^(k e)) =
      ∏ e, drawMoment p (k e) := by
  classical
  simp_rw [drawMoment, add_comm ((1-p)*_)]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun Ω _ => ?_
  have on (e) (h : e ∈ Ω) : (prefixDraw p Ω e)^(k e) = ((1-p)/p)^(k e) := by simp [prefixDraw, h]
  have off (e) (h : e ∈ Finset.univ \ Ω) : (prefixDraw p Ω e)^(k e) = (-1:ℝ)^(k e) := by
    simp [prefixDraw, (Finset.mem_sdiff.mp h).2, hp.ne']
  rw [← Finset.prod_sdiff (Finset.subset_univ Ω), Finset.prod_congr rfl on, Finset.prod_congr rfl off,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ Ω), bernoulliWeight]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Entry]; ring

end
end MatrixCompletion.Online
