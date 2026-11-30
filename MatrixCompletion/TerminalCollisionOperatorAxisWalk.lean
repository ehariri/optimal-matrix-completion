import MatrixCompletion.TerminalRegisterAxisWalk
import MatrixCompletion.ReferenceDrift

/-! # Removing identity edges from a physical frame walk -/
namespace MatrixCompletion.Online.AxisRegister
open Matrix Register
open scoped BigOperators Classical
noncomputable section
variable {n r q : ℕ} {ι β : Type*}

/-- The physical root row multiplied by the ordered rank-one frame matrices. -/
def frameRow (U : Mat n r) (f : Fin n) (xs : List (Fin n)) : Fin r → ℝ :=
  U f ᵥ* (xs.map fun i => vecMulVec (U i) (U i)).prod

/-- In physical order, retain the target of each active projection edge. -/
def targets : {q : ℕ} → (Fin (q+1) → ι) → (Fin q → Bool) → List ι
  | 0,_,_ => []
  | q+1,z,b => if b 0 then z 1::targets (Fin.tail z) (Fin.tail b) else targets (Fin.tail z) (Fin.tail b)

theorem targets_length (z : Fin (q+1) → ι) (b : Fin q → Bool) :
    (targets z b).length=∑ j : Fin q,if b j then 1 else 0 := by
  induction q with
  | zero => simp [targets]
  | succ q ih =>
    rw [Fin.sum_univ_succ,targets]
    cases e : b 0 <;> simp [ih,Fin.tail,Nat.add_comm]

private theorem tail_respects (z : Fin (q+2) → ι) (b : Fin (q+1) → Bool) (a : ι → β) (c : respects z b a) :
    respects (Fin.tail z) (Fin.tail b) a := fun j off => c j.succ off

/-- Each axis class is either the physical root or the target of an active
projection edge, including when identities run across the first few visits. -/
theorem root_or_target (z : Fin (q+1) → ι) (b : Fin q → Bool) (a : ι → β) (c : respects z b a) (j : Fin (q+1)) :
    a (z j)=a (z 0) ∨ a (z j)∈(targets z b).map a := by
  induction q with
  | zero => left; exact congrArg (a ∘ z) (Fin.ext (by omega))
  | succ q ih =>
    cases j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j =>
      have small := ih (Fin.tail z) (Fin.tail b) (tail_respects z b a c) j
      change a (z j.succ)=a (z 1) ∨ a (z j.succ)∈(targets (Fin.tail z) (Fin.tail b)).map a at small
      rw [targets]; cases e : b 0
      · have eqn : a (z 0)=a (z 1) := c 0 e
        simpa only [Bool.false_eq_true,if_false,eqn] using small
      · simp only [if_true,List.map_cons,List.mem_cons]; tauto

end
end MatrixCompletion.Online.AxisRegister
