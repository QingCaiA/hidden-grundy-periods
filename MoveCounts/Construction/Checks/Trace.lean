import Lean
open Lean

/-- Inspect only the constants of the local mathematical modules. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [entry] := args | throw (IO.userError "one entry required")
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let env ← importModules #[{module := entry.toName}] {} 0
  let b := base.toKernelEnv
  for (n,ci) in env.constants do
    if (b.find? n).isSome then continue
    IO.println s!"N\t{n}"
    for m in ci.getUsedConstantsAsSet do
      if (b.find? m).isNone then
        IO.println s!"E\t{n}\t{m}"

