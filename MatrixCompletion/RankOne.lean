import MatrixCompletion.Foundations

namespace MatrixCompletion.LocalIsometryProof

open scoped BigOperators Matrix
noncomputable section

variable {n₁ n₂ r : ℕ} {M : Mat n₁ n₂}

def entryVector (Z : Mat n₁ n₂) (a : Fin (n₁ * n₂)) : ℝ :=
  let e := finProdFinEquiv.symm a; Z e.1 e.2

def entryMatrix (x : Fin (n₁ * n₂) → ℝ) : Mat n₁ n₂ :=
  fun i j => x (finProdFinEquiv (i,j))

theorem entryVector_entryMatrix (x : Fin (n₁ * n₂) → ℝ) :
    entryVector (entryMatrix x) = x :=
  funext fun a => congrArg x (finProdFinEquiv.apply_symm_apply a)

theorem entryVector_dot (A B : Mat n₁ n₂) :
    dotProduct (entryVector A) (entryVector B) = frobeniusInner A B := by
  unfold dotProduct; rw [← finProdFinEquiv.sum_comp]
  simp [entryVector, Fintype.sum_prod_type, frobeniusInner]

def projectedEntry (S : CompactSVD M r) (e : Entry n₁ n₂) : Mat n₁ n₂ :=
  tangentProj S (Matrix.single e.1 e.2 1)

def entryOuter (S : CompactSVD M r) (e : Entry n₁ n₂) : Mat (n₁*n₂) (n₁*n₂) :=
  let v := entryVector (projectedEntry S e); Matrix.vecMulVec v v

theorem entryOuter_mulVec (S : CompactSVD M r) (e : Entry n₁ n₂) (Z : Mat n₁ n₂) :
    entryOuter S e *ᵥ entryVector Z =
      frobeniusInner (projectedEntry S e) Z • entryVector (projectedEntry S e) := by
  rw [entryOuter, Matrix.vecMulVec_mulVec, entryVector_dot]; funext a; exact mul_comm _ _

theorem tangentProj_contraction (S : CompactSVD M r) (Z : Mat n₁ n₂) :
    frobeniusNorm (tangentProj S Z) ≤ frobeniusNorm Z := by
  have h := (le_abs_self _).trans (abs_frobeniusInner_le (tangentProj S Z) Z)
  rw [show frobeniusInner (tangentProj S Z) Z = frobeniusNorm (tangentProj S Z)^2 by
    rw [frobeniusNorm_sq, ← tangentProj_selfAdjoint S (tangentProj S Z), tangentProj_idem]] at h
  nlinarith [show 0 ≤ frobeniusNorm Z from Real.sqrt_nonneg _,
    sq_nonneg (frobeniusNorm (tangentProj S Z) - frobeniusNorm Z)]

theorem entryVector_energy (Z : Mat n₁ n₂) :
    (∑ a, entryVector Z a ^ 2) = frobeniusNorm Z ^ 2 := by
  rw [frobeniusNorm_sq]; simpa only [sq, dotProduct] using entryVector_dot Z Z

end
end MatrixCompletion.LocalIsometryProof
