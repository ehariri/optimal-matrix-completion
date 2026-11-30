import Mathlib

/-! # Squared operator bounds for a finite matrix and its transpose -/
namespace MatrixCompletion.Online.Register
open Matrix
open scoped BigOperators Classical
noncomputable section

/-- A squared operator bound on a finite coefficient array, independently
of the enumeration of its row and column indices. -/
def EnergyBound {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℝ) (h : ℝ) : Prop :=
  ∀ x : J → ℝ,(∑ i,(∑ j,A i j*x j)^2)≤h*∑ j,(x j)^2

variable {I J : Type*} [Fintype I] [Fintype J]

theorem EnergyBound.transpose {C : I → J → ℝ} {a : ℝ} (ha : 0≤a) (h : EnergyBound C a) :
    EnergyBound (fun j i => C i j) a := by
  intro y
  let x (j:J) := ∑i,C i j*y i
  let U := ∑j,(x j)^2
  let V := ∑i,(y i)^2
  have un : 0≤U := Finset.sum_nonneg fun j _ => sq_nonneg _
  have vn : 0≤V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have eq : U=∑i,y i*(∑j,C i j*x j) := by
    dsimp only [U]; simp only [Finset.mul_sum]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    change (x j)^2=∑ i,y i*(C i j*x j)
    rw [show (x j)^2=x j*x j by ring]
    conv_lhs => lhs; unfold x
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun i => ∑j,C i j*x j)
  rw [←eq] at cs
  change U^2≤V* _ at cs
  have cap := cs.trans (mul_le_mul_of_nonneg_left (h x) vn)
  change U≤a*V
  exact le_of_not_gt (fun bad => by have pos : 0<U := (mul_nonneg ha vn).trans_lt bad; nlinarith only [cap,mul_lt_mul_of_pos_right bad pos])

end
end MatrixCompletion.Online.Register
