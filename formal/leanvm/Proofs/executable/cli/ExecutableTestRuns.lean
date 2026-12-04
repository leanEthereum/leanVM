import ExecutableTests.Prover.Whir

/-!
# `executable-test-runs`: the executable prover's tests' runs, compiled

`lake exe executable-test-runs` evaluates the executable prover's checks too slow for the
interpreter (`SnarkTests/Runs.lean`): its Keccak and WHIR provers' runs. Their inputs and expected
values stay in their test modules; this lists them. They run on a few threads, each printed with its
time; `executable-test-runs NAME…` runs those whose name contains a `NAME`. The exit code is `0`
when every run passes.
-/

open LeanVMTests SnarkTests

/-- Every module's runs, by module. -/
def modules : List (String × Runs) := [
  ("Prover.Keccak", Prover.Keccak.runs),
  ("Prover.Whir", Prover.Whir.runs)]

/-- The driver (`SnarkTests.runMain`). -/
def main (args : List String) : IO UInt32 :=
  runMain (moduleRuns modules) args
