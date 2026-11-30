import MatrixCompletion.TerminalSingleRepeatTraceClasses

/-! # Assigning one site to each block of a physical trace partition -/
namespace MatrixCompletion.Online.Register.DirectMoment
open Register Matrix
open scoped BigOperators Classical
noncomputable section
variable {m n a b d k : ℕ}
local notation "E" => Entry m n
local notation "Pos" => Fin (k*(2*d))
local notation "Tuple" => (Fin d → E)

private def traceInputEquiv : (Fin k → Tuple × Tuple) ≃ (Pos → E) where
  toFun := traceSite id
  invFun x j := (fun i => x (wordPositions k d (j,0,i)), fun i => x (wordPositions k d (j,1,i)))
  left_inv a := by funext j; apply Prod.ext <;> funext i <;> simp [traceSite]
  right_inv x := by
    funext j; obtain ⟨⟨i,s,t⟩,rfl⟩ := (wordPositions k d).surjective j
    fin_cases s <;> simp [traceSite]

theorem partition_cost (P : Finpartition (Finset.univ : Finset Pos)) (L : ℝ) :
    (∏ B ∈ P.parts, L^(B.card-1)) = L^(k*(2*d)-P.parts.card) := by
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_tsub_distrib _ (fun B hB => (P.nonempty_of_mem_parts hB).card_pos)]
  simp [P.sum_card_parts]


def tag (P : Finpartition (Finset.univ : Finset Pos)) (g : Fin k × Fin 2) (i : Fin d) :=
  TracePartition.blockTag P (wordPositions k d (g.1,g.2,i))

theorem tag_cover (P : Finpartition (Finset.univ : Finset Pos)) (a : P.parts) :
    ∃ g i,tag P g i=a := by
  obtain ⟨j,hj⟩ := P.nonempty_of_mem_parts a.property
  obtain ⟨⟨p,s,i⟩,rfl⟩ := (wordPositions k d).surjective j
  exact ⟨(p,s),i,Subtype.ext (P.part_eq_of_mem a.property hj)⟩

theorem regroup (P : Finpartition (Finset.univ : Finset Pos)) (C : (Fin d→E) → Mat a b) :
    partitionContraction (traceWord C) (traceSite id) P.parts =
      ∑ y : P.parts→E, (List.ofFn (fun j : Fin k =>
        (C (y ∘ tag P (j,0))).transpose * C (y ∘ tag P (j,1)))).prod.trace := by
  let e := traceInputEquiv (k:=k) (d:=d) (m:=m) (n:=n)
  let F (x : Pos → E) := if ∀B∈P.parts,onBlock x B then traceWord C (e.symm x) else 0
  unfold partitionContraction
  calc
    _ = ∑ u,F (e u) := by
      apply Finset.sum_congr rfl; intro u _
      simp only [F,Equiv.symm_apply_apply]
      simp only [show e u=traceSite id u from rfl]; split_ifs <;> rfl
    _ = ∑ x,F x := e.sum_comp F
    _ = _ := TracePartition.constrained_sum P (fun a => traceWord C (e.symm a))

end
end MatrixCompletion.Online.Register.DirectMoment
