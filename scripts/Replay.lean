import Lean.Replay

open Lean

/-- Replay the public proof's modules in import order, starting with Mathlib. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{ module := `MatrixCompletion }] {}
  let mut checked ← importModules #[{ module := `Mathlib }] {}
  let mut replayed := 0
  let mut skipped := 0
  let mut modules := 0
  for mod in project.header.modules, data in project.header.moduleData do
    if !Name.isPrefixOf `MatrixCompletion mod.module || data.constants.isEmpty then
      continue
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      -- Two modules can generate the same helper. Count it once after comparing both copies.
      if let some prior := checked.toKernelEnv.find? ci.name then
        unless prior.levelParams == ci.levelParams && prior.type == ci.type &&
            prior.value? true == ci.value? true do
          throw (IO.userError s!"conflicting declarations for {ci.name}")
        continue
      decls := decls.insert ci.name ci
    let next ← Environment.replay decls checked
    -- Carry the checked constants forward and give the next module its own private-name scope.
    checked := Environment.ofKernelEnv next.toKernelEnv
    for (name, _) in decls do
      unless (checked.toKernelEnv.find? name).isSome do
        throw (IO.userError s!"missing replayed declaration {name}")
    modules := modules + 1
    replayed := replayed + decls.size
  unless (checked.toKernelEnv.find? `MatrixCompletion.matrix_completion_information_limit).isSome do
    throw (IO.userError "the replay did not reach the public recovery theorem")
  unless (checked.toKernelEnv.find? `MatrixCompletion.Minimax.square_minimax_lower_bound).isSome do
    throw (IO.userError "the replay did not reach the square minimax lower bound")
  IO.println s!"Replayed {replayed} declarations from {modules} modules. Skipped {skipped} runtime helpers."
