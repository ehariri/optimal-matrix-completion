import Lean.Replay

open Lean

private def recoveryModules := [`PaperStatement, `ReleasedStatement, `SpectralBridge, `StatementBridge]
private def minimaxModules := [`PaperMinimax, `MinimaxBridge]

/-- Follow audit and project declarations, treating Mathlib as the common starting point. -/
private partial def dependencies (env : Environment) (todo : List Name) (seen : NameSet := {}) :
    NameSet := Id.run do
  let n :: ns := todo | return seen
  if seen.contains n then return dependencies env ns seen
  let some i := env.getModuleIdxFor? n | return dependencies env ns seen
  let moduleName := env.header.moduleNames[i.toNat]!
  unless moduleName.getRoot == `MatrixCompletion || minimaxModules.contains moduleName do
    return dependencies env ns seen
  let some d := env.find? n | return dependencies env ns seen
  return dependencies env (d.getUsedConstantsAsSet.toList ++ ns) (seen.insert n)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let bundle ← importModules #[{ module := `StatementBridge }, { module := `MinimaxBridge },
    { module := `CandesTaoFixedPair }] {}
  let mut checked ← importModules #[{ module := `MatrixCompletion }] {}
  let modules := recoveryModules ++ minimaxModules ++ [`CandesTaoFixedPair]
  let mut replayed := 0
  let mut skipped := 0
  for mod in bundle.header.modules, data in bundle.header.moduleData do
    unless modules.contains mod.module do continue
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      decls := decls.insert ci.name ci
    let next ← Environment.replay decls checked
    checked := Environment.ofKernelEnv next.toKernelEnv
    replayed := replayed + decls.size
  let bridge := `IndependentMinimaxAudit.statement_iff
  let result := `IndependentMinimaxAudit.paper_theorem
  let released := `MatrixCompletion.Minimax.square_minimax_lower_bound
  for name in [`IndependentAudit.statement_iff, `IndependentAudit.paper_theorem, bridge, result,
      `CandesTaoFixedPair.fixed_pair_collision_le, `CandesTaoFixedPair.counterexample] do
    unless (checked.toKernelEnv.find? name).isSome do
      throw (IO.userError s!"kernel replay did not reach {name}")
  let bridgeDeps := dependencies bundle [bridge]
  if bridgeDeps.contains released then
    throw (IO.userError "the equivalence already uses the released lower bound")
  for required in [`IndependentMinimaxAudit.risk_toDecoder, `IndependentMinimaxAudit.risk_toEstimator,
      `IndependentMinimaxAudit.matrix_class_iff] do
    unless bridgeDeps.contains required do
      throw (IO.userError s!"the equivalence omitted {required}")
  let resultDeps := dependencies bundle [result]
  unless resultDeps.contains bridge && resultDeps.contains released do
    throw (IO.userError "the paper minimax theorem must use both the bridge and the release")
  IO.println s!"Replayed {replayed} audit declarations. Skipped {skipped} runtime helpers."
  IO.println "Checked both paper statements, the minimax proof dependencies and the fixed-pair counterexample."
