import GuestTests.CoreDataCheck
import GuestTests.DiscreteLog
import GuestTests.Hints
import GuestTests.OpcodeCounts
import ZkvmTests.Protocol.EndToEnd.Front.Layout

/-!
# `test-runs`: the tests' runs, compiled

`lake exe test-runs` evaluates the checks too slow for the interpreter (`SnarkTests/Runs.lean`):
a toy protocol run, the discrete logarithm, the honest hint generator, the guest's opcode counts,
the guest's core data against its expansion (the prover's runs are
`executable-test-runs`'s, `leanvm/Proofs/executable/cli/ExecutableTestRuns.lean`).
Their inputs and expected values stay in their test modules; this lists them. They run on a few
threads, each printed with its time; `test-runs NAME…` runs those whose name contains a `NAME`.
Run it under `lake env` (as `lake exe` does): the core data is read from its `.olean`. The exit
code is `0` when every run passes.
-/

open Lean LeanVMTests SnarkTests

/-- Every list of runs, by its namespace under `LeanVMTests`. -/
def modules : List (String × Runs) := [
  ("Guest.DiscreteLog", Guest.DiscreteLog.runs),
  ("Guest.Hints", Guest.Hints.runs),
  ("Guest.OpcodeCounts", Guest.OpcodeCounts.runs),
  ("Protocol.EndToEnd.Front.Layout", Protocol.EndToEnd.Front.Layout.runs)]

/-- `GuestTests/CoreDataCheck.lean`'s check, on the environment of `Guest.CoreData`. -/
def coreData : IO Bool := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Guest.CoreData }] {} 0 (loadExts := false)
  match Guest.CoreData.check env with
  | .ok () => return true
  | .error e => IO.eprintln e; return false

/-- The driver (`SnarkTests.runMain`). -/
def main (args : List String) : IO UInt32 :=
  runMain (moduleRuns modules ++
    [("Guest.CoreData: the core data is the renumbered expansion", coreData)]) args
