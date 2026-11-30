import Mathlib

/-! # Coordinate identifications on a physical frame axis -/
namespace MatrixCompletion.Online.Register
open scoped BigOperators Classical
noncomputable section
variable {ι α : Type*} {q : ℕ}

/-- An identity edge equates the two axis coordinates of its endpoints. -/
def identityEdge (z : Fin (q+1) → ι) (active : Fin q → Bool) (a b : ι) :=
  ∃ j,active j=false ∧ z j.castSucc=a ∧ z j.succ=b

def respects (z : Fin (q+1) → ι) (active : Fin q → Bool) (x : ι → α) :=
  ∀ j,active j=false → x (z j.castSucc)=x (z j.succ)

end
end MatrixCompletion.Online.Register
