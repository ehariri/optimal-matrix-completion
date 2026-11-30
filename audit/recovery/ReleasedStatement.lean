import MatrixCompletion

open Lean Elab Tactic Meta

/-- Reuse the universal proof stored inside the public existential theorem.
The kernel checks the extracted proof at the new type. -/
elab "releasedRecoveryWitness" : tactic => liftMetaTactic fun goal => do
  let .thmInfo thm ← getConstInfo `MatrixCompletion.matrix_completion_information_limit
    | throwError "Expected the released recovery theorem"
  let mut proof := thm.value
  for constructorName in [`Exists.intro, `Exists.intro, `And.intro, `And.intro] do
    proof ← whnf proof
    unless proof.getAppFn.isConstOf constructorName do
      throwError "Expected {constructorName} in the released recovery theorem"
    let some tail := proof.getAppArgs.back? | throwError "Missing constructor field"
    proof := tail
  unless ← isDefEq (← inferType proof) (← goal.getType) do
    throwError "The released witnesses prove a different statement"
  goal.assign proof
  pure []

namespace IndependentAudit
open MatrixCompletion

def ReleasedClaim : Prop :=
  ∀ (n₁ n₂ r : ℕ) (M : Mat n₁ n₂) (S : CompactSVD M r) (μ p : ℝ),
    0 < n₁ → 0 < n₂ → 0 < r → 1 ≤ μ → 0 ≤ p → p ≤ 1 → Incoherent S μ →
    (2 : ℝ)^38 * μ * (r : ℝ) * Real.log ((n₁ : ℝ) + n₂) / (↑(min n₁ n₂) : ℝ) ≤ p →
    1 - Real.rpow ((n₁ : ℝ) + n₂) (-(3 : ℝ)) ≤ successProbability p M

theorem released_exact_constants : ReleasedClaim := by
  unfold ReleasedClaim
  rw [show (2 : ℝ)^38 = 274877906944 by norm_num]
  releasedRecoveryWitness

end IndependentAudit
