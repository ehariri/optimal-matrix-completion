import MatrixCompletion
import Lean.Util.CollectAxioms

/-! # Audit of the recovery proof

Building this file checks three things:

1. the public theorem proves the statement spelled out below in full;
2. the public theorem depends only on Lean's three standard axioms;
3. so does every other declaration in every module of this project.

The build fails if any of them does not hold.
-/

open MatrixCompletion in
/-- The statement of `matrix_completion_information_limit`, written out without
the `InformationLimit` abbreviation. -/
example :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n₁ n₂ r : ℕ) (M : Mat n₁ n₂) (S : CompactSVD M r) (μ p : ℝ),
        0 < n₁ → 0 < n₂ → 0 < r →
        1 ≤ μ → 0 ≤ p → p ≤ 1 → Incoherent S μ →
        C * μ * (r : ℝ) * Real.log ((n₁ : ℝ) + n₂) / (↑(min n₁ n₂) : ℝ) ≤ p →
        1 - Real.rpow ((n₁ : ℝ) + n₂) (-c) ≤ successProbability p M :=
  matrix_completion_information_limit

/-- info: 'MatrixCompletion.matrix_completion_information_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.matrix_completion_information_limit

/-- info: 'MatrixCompletion.Minimax.square_minimax_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MatrixCompletion.Minimax.square_minimax_lower_bound

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut state : CollectAxioms.State := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if Name.isPrefixOf `MatrixCompletion mod.module then
      for decl in data.constants do
        let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
        state := next
        let unexpected := state.axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          throwError "{decl.name} depends on unapproved axioms {unexpected}"
