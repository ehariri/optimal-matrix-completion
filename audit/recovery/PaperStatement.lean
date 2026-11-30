import Mathlib

open scoped BigOperators Matrix

namespace MatrixCompletionPaperStatement

/-- A compact SVD with the stated bounds on the squared row norms of its two frames. -/
def Incoherent {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) (r : ℕ) (μ : ℝ) : Prop :=
  ∃ (U : Matrix (Fin n₁) (Fin r) ℝ) (V : Matrix (Fin n₂) (Fin r) ℝ)
    (σ : Fin r → ℝ),
    Uᵀ * U = 1 ∧
    Vᵀ * V = 1 ∧
    (∀ k, 0 < σ k) ∧
    M = U * Matrix.diagonal σ * Vᵀ ∧
    (∀ i, (∑ k, (U i k) ^ 2) ≤ μ * (r : ℝ) / (n₁ : ℝ)) ∧
    (∀ j, (∑ k, (V j k) ^ 2) ≤ μ * (r : ℝ) / (n₂ : ℝ))

/-- Sum of the square roots of all eigenvalues of the real Gram matrix, with multiplicity. -/
noncomputable def nuclearNorm {n₁ n₂ : ℕ} (X : Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  let hGram : (Xᵀ * X).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_transpose_mul_self X
  ∑ j : Fin n₂, Real.sqrt (hGram.eigenvalues j)

abbrev ObservationMask (n₁ n₂ : ℕ) := Fin n₁ × Fin n₂ → Bool

/-- Matrices that agree with `M` on every observed entry. -/
def feasibleSet {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : ObservationMask n₁ n₂) : Set (Matrix (Fin n₁) (Fin n₂) ℝ) :=
  {X | ∀ i j, Ω (i, j) = true → X i j = M i j}

def IsUniqueNuclearNormMinimizer {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : ObservationMask n₁ n₂) : Prop :=
  M ∈ feasibleSet M Ω ∧
  IsMinOn nuclearNorm (feasibleSet M Ω) M ∧
  ∀ X ∈ feasibleSet M Ω, IsMinOn nuclearNorm (feasibleSet M Ω) X → X = M

/-- Probability mass of one mask under independent Bernoulli sampling. -/
def bernoulliMaskWeight {n₁ n₂ : ℕ} (p : ℝ) (Ω : ObservationMask n₁ n₂) : ℝ :=
  ∏ ij : Fin n₁ × Fin n₂, if Ω ij then p else 1 - p

noncomputable def recoveryProbability {n₁ n₂ : ℕ}
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (p : ℝ) : ℝ := by
  classical
  exact ∑ Ω ∈ Finset.univ.filter (IsUniqueNuclearNormMinimizer M), bernoulliMaskWeight p Ω

/-- The paper's noiseless matrix completion theorem at the constant `2^38`. -/
def Claim : Prop :=
  ∀ (n₁ n₂ r : ℕ) (μ : ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) (p : ℝ),
    0 < n₁ → 0 < n₂ → 0 < r → 1 ≤ μ →
    M.rank = r → Incoherent M r μ → p ∈ Set.Icc (0 : ℝ) 1 →
    let D : ℕ := n₁ + n₂
    (2 : ℝ) ^ 38 * μ * (r : ℝ) * Real.log (D : ℝ) / ((min n₁ n₂ : ℕ) : ℝ) ≤ p →
    1 - ((D : ℝ) ^ 3)⁻¹ ≤ recoveryProbability M p

end MatrixCompletionPaperStatement
