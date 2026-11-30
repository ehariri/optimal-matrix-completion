import Mathlib

/-! Independent formulation of Theorem D.1 of *Optimal Matrix Completion*. -/

namespace PaperMinimax

open MeasureTheory
open scoped BigOperators

noncomputable section

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
/-- The usual Borel events on the finite-dimensional real matrix space. -/
local instance (n : ℕ) : MeasurableSpace (Square n) := borel (Square n)

abbrev Frame (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ
abbrev Mask (n : ℕ) := Finset (Fin n × Fin n)
abbrev Observation (n : ℕ) := Fin n → Fin n → Option ℝ

/-- The estimator receives the location and real value of every sampled entry. -/
def observe {n : ℕ} (M : Square n) (s : Mask n) : Observation n :=
  fun i j => if (i, j) ∈ s then some (M i j) else none

/-- Output distribution conditional on the observed data, including private randomness. -/
abbrev Estimator (n : ℕ) := Observation n → ProbabilityMeasure (Square n)

/-- Probability of exactly the indicated mask under independent Bernoulli sampling. -/
def maskMass {n : ℕ} (p : ℝ) (s : Mask n) : ℝ :=
  p ^ s.card * (1 - p) ^ (n * n - s.card)

/-- Probability of failing to reconstruct this fixed input exactly. -/
def errorProbability {n : ℕ} (p : ℝ) (estimate : Estimator n) (M : Square n) : ℝ :=
  ∑ s : Mask n, maskMass p s *
    (estimate (observe M s)).toMeasure.real {A | A ≠ M}

/-- Both singular frames in a compact SVD obey the squared row norm bound. -/
def Incoherent {n : ℕ} (M : Square n) (r : ℕ) (μ : ℝ) : Prop :=
  ∃ (U V : Frame n r) (σ : Fin r → ℝ),
    (∀ k, 0 < σ k) ∧
    U.transpose * U = 1 ∧ V.transpose * V = 1 ∧
    M = U * Matrix.diagonal σ * V.transpose ∧
    (∀ i, ∑ k, (U i k) ^ 2 ≤ μ * (r : ℝ) / (n : ℝ)) ∧
    (∀ j, ∑ k, (V j k) ^ 2 ≤ μ * (r : ℝ) / (n : ℝ))

/-- The finite square minimax bound in Theorem D.1. -/
def finiteSquareMinimax : Prop :=
  ∀ (n r : ℕ) (μ p : ℝ),
    1 ≤ r → 4 * r ≤ n →
    1 ≤ μ → μ ≤ (n : ℝ) / (r : ℝ) →
    0 ≤ p → p ≤ min (1 / 2) (μ * (r : ℝ) * Real.log (n : ℝ) / (16 * (n : ℝ))) →
    ∀ estimate : Estimator n, ∃ M : Square n,
      M.rank = r ∧ Incoherent M r μ ∧
      (1 - Real.exp (-(Real.sqrt (n : ℝ)) / 2)) / 2 ≤ errorProbability p estimate M

end
end PaperMinimax
