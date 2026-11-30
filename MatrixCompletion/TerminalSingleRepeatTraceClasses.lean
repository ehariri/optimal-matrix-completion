import MatrixCompletion.TerminalSingleRepeatTraceReveal

/-! # Assigning a free site to each block of a trace partition -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

namespace TracePartition

variable (P : Finpartition (Finset.univ : Finset ι))

/-- The free coordinate carrying the common label of a partition block. -/
def blockTag (j : ι) : P.parts := ⟨P.part j, P.part_mem.mpr (Finset.mem_univ _)⟩

variable {n₁ n₂ : ℕ}
local notation "E" => Entry n₁ n₂

def blockAssignments :
    (P.parts → E) ≃ {w : ι → E // ∀ B ∈ P.parts, onBlock w B} where
  toFun z := ⟨fun t => z (blockTag P t), fun B hb i hi j hj =>
    congrArg z (Subtype.ext ((P.part_eq_of_mem hb hi).trans (P.part_eq_of_mem hb hj).symm))⟩
  invFun w B := w.val (P.nonempty_of_mem_parts B.property).choose
  left_inv z := by
    funext B; apply congrArg z
    exact Subtype.ext (P.part_eq_of_mem B.property (P.nonempty_of_mem_parts B.property).choose_spec)
  right_inv w := by
    apply Subtype.ext; funext t
    let B := blockTag P t
    exact w.property B.val B.property _ (P.nonempty_of_mem_parts B.property).choose_spec t
      (P.mem_part (Finset.mem_univ t))

theorem constrained_sum (w : (ι → E) → ℝ) :
    (∑ a : ι → E, if ∀ B ∈ P.parts, onBlock a B then w a else 0) =
      ∑ z : P.parts → E, w (fun t => z (blockTag P t)) := by
  rw [←Finset.sum_filter, Finset.sum_subtype (p:=fun a : ι → E => ∀ B ∈ P.parts, onBlock a B) _ (by simp) w]
  exact ((blockAssignments P (n₁:=n₁) (n₂:=n₂)).sum_comp (fun a => w a.val)).symm

end TracePartition
end
end MatrixCompletion.Online.Register
