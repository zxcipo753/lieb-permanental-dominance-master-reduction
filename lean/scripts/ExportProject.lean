import LeanExport.Basic

/-!
Run with `lake env lean --run scripts/ExportProject.lean`. The normal exporter
also includes unrelated imports when invoked without a list of declarations.
Select the declarations by their defining module and let the toolchain's
exporter recursively include all dependencies.
-/

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := `LiebMasterReductionLean
  let env ← importModules #[{module := root}] {}
  let mut selected := #[]
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf name then
      modules := modules + 1
      for decl in data.constants do
        if decl.isAxiom then
          throw (IO.userError s!"unexpected declaration {decl.name}")
        -- Nanoda accepts safe declarations. Skip compiler implementations such as _unsafe_rec.
        -- Dependencies of the selected declarations are still exported by LeanExport.
        unless decl.isUnsafe || decl.isPartial do selected := selected.push decl.name
  if modules == 0 || selected.isEmpty then
    throw (IO.userError "empty project export")
  (← IO.getStderr).putStrLn s!"Selected {selected.size} declarations from {modules} modules"
  if args == ["--list"] then
    for name in selected do IO.println name
  else
    LeanExport.dumpEnv env (some selected.toList)
