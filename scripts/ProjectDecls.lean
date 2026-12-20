import Lean
open Lean

/-! Prints every non-internal constant declared in the project's own modules
(the libraries listed on the command line), one per line, for `lean4export`. -/

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.map String.toName
  let env ← importModules (roots.toArray.map fun m => { module := m }) {}
  let isOurs (mod : Name) : Bool := roots.any (·.isPrefixOf mod)
  for (c, _) in env.constants.toList do
    if c.isInternal then continue
    if let some idx := env.getModuleIdxFor? c then
      if isOurs (env.header.moduleNames[idx.toNat]!) then
        IO.println c
