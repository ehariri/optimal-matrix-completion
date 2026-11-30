import MatrixCompletion.TerminalSingleRepeatTraceCount

/-! # A deterministic cumulant contraction criterion for moments of signed scalar traces -/
namespace MatrixCompletion.Online.Register
open SampleReuse
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [DecidableEq ι] {α : Type*} [Fintype α] {n₁ n₂ : ℕ}
local notation "E" => Entry n₁ n₂
local notation "Samp" => Sample n₁ n₂

def partitionContraction (w : α → ℝ) (label : α → ι → E) (R : Finset (Finset ι)) :=
  ∑ a:α, if ∀ B ∈ R, onBlock (label a) B then w a else 0

/-- Peel a cumulant block, imposing its equality constraint on the coefficient weight. -/
private theorem occurrence_bound {p L b : ℝ} (hp : 0<p) (hp₁ : p≤1) (ln : 0≤L) (bp : 0<b) (b1 : b≤1)
    (label : α → ι → E) (s : Finset ι) (width : 8*(s.card:ℝ)*(L/p)≤b^2)
    (w : α → ℝ) (K : ℝ) (kn : 0≤K) (test : ∀ P : Finpartition s, (∀ B ∈ P.parts, 2 ≤ B.card) →
      |partitionContraction w label P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)) :
    |∑ a, w a * occurrenceMoment p s (label a)| ≤ K*b^s.card := by
  induction s using Finset.case_strong_induction_on generalizing w K with
  | h₀ => simpa [partitionContraction, occurrenceMoment, drawMoment, Finpartition.empty] using
               test (Finpartition.empty (Finset ι)) (by simp [Finpartition.empty])
  | h₁ i U fresh ih =>
    have budget : 8*(U.card:ℝ)*(L/p) ≤ b^2 := le_trans (by gcongr; exact Finset.subset_insert ..) width
    simp_rw [occurrenceMoment_insert p U i fresh, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.card_insert_of_notMem fresh]
    refine (Finset.abs_sum_le_sum_abs ..).trans <| le_trans ?_ (mul_le_mul_of_nonneg_left
      (block_step_cost hp hp₁ ln bp b1 U budget) kn)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    have sub := Finset.mem_powerset.mp hB
    have ib : i ∉ B := fun h => fresh (sub h)
    let A := insert i B
    let v (a : α) := if onBlock (label a) A then w a else 0
    have factor : (∑ a, w a * (if onBlock (label a) A then drawCumulant p B.card *
          occurrenceMoment p (U\B) (label a) else 0)) =
        drawCumulant p B.card * ∑ a, v a * occurrenceMoment p (U\B) (label a) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; unfold v; split_ifs <;> ring
    rw [factor, abs_mul]
    by_cases singleton : B.card=0
    · simp [singleton, drawCumulant_one hp]
    -- A residual partition extends by the chosen block, so its contraction costs one additional factor.
    have residual := ih (U\B) Finset.sdiff_subset
      (le_trans (by gcongr; exact Finset.sdiff_subset) budget) v (K*L^B.card)
      (mul_nonneg kn (pow_nonneg ln _)) (fun P all => by
        let Q : Finpartition (insert i U) := P.extend (b:=A) (Finset.insert_nonempty ..).ne_empty
          (by rw [Finset.disjoint_left]; simp [A]; grind)
          (by ext j; simp [A]; grind)
        have newBlock : A ∉ P.parts := fun h => fresh (Finset.sdiff_subset (P.le h (Finset.mem_insert_self ..)))
        have cardA : A.card = B.card+1 := Finset.card_insert_of_notMem ib
        have cap := test Q (by
          change ∀ D ∈ insert A P.parts, _
          intro D hd; rcases Finset.mem_insert.mp hd with rfl | h
          · omega
          · exact all D h)
        change |partitionContraction w label (insert A P.parts)| ≤ _ at cap
        have eq : partitionContraction v label P.parts = partitionContraction w label (insert A P.parts) := by
          apply Finset.sum_congr rfl; intro a _; simp [v]; split_ifs <;> tauto
        rw [eq]
        simpa [Q, Finpartition.extend, Finset.prod_insert newBlock, A, Finset.card_insert_of_notMem ib,
          mul_assoc] using cap)
    rw [Finset.card_sdiff_of_subset sub] at residual
    exact (mul_le_mul_of_nonneg_left residual (abs_nonneg _)).trans_eq (by ring)

theorem trace_moment_of_contractions (p L b K : ℝ) (hp : 0<p) (hp₁ : p≤1) (ln : 0≤L) (bp : 0<b) (b1 : b≤1)
    (kn : 0≤K) (s : Finset ι) (width : 8*(s.card:ℝ)*(L/p)≤b^2) (w : α → ℝ) (label : α → ι → E)
    (test : ∀ P : Finpartition s, (∀ B ∈ P.parts, 2 ≤ B.card) →
      |partitionContraction w label P.parts| ≤ K * ∏ B ∈ P.parts, L^(B.card-1)) :
    |∑ Ω:Samp, bernoulliWeight p Ω * ∑ a:α, w a * ∏ j∈s, prefixDraw p Ω (label a j)| ≤ K*b^s.card := by
  have moment (a : α) : (∑ Ω : Samp, bernoulliWeight p Ω * ∏ j ∈ s, prefixDraw p Ω (label a j)) =
      occurrenceMoment p s (label a) := by
    unfold occurrenceMoment; rw [← terminal_draw_moments hp]
    apply Finset.sum_congr rfl; intro Ω _; congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (s:=s) (t:=Finset.univ) (g:=label a) (fun _ _ => Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun e _ => by
      rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [mul_left_comm (bernoulliWeight p _) (w _), ← Finset.mul_sum, moment]
  exact occurrence_bound hp hp₁ ln bp b1 label s width w K kn test

end
end MatrixCompletion.Online.Register
