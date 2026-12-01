module

/-!
# Tests: the runs, compiled

A check too slow for the interpreter is a run: `test_runs X := [(name, fun _ ↦ check), …]` in its
test module defines `X`, which `cli/TestRuns.lean` lists, and `lake exe test-runs` evaluates it
compiled (check-all runs it after the build). Each run is evaluated when called, not when the
executable starts (`compiler.extract_closed`), so the executable times it and can run one alone.
A closed definition a run's module imports is evaluated when the executable starts: keep a costly
one `noncomputable` where nothing runs it (as `LeanVM.Guest.End.bytecode`). A check that reads a file is a
`FileRuns` entry, never an `#eval`: Lake does not rebuild a module when a file it read changes.
-/

namespace LeanVMTests

@[expose] public section

/-- A test module's runs: each a name and its check. -/
abbrev Runs := List (String × (Unit → Bool))

/-- A test module's runs that read this repository's files when they run (the test programs): each a name and its
check, which throws naming what fails. -/
abbrev FileRuns := List (String × IO Unit)

/-- `test_runs X := [(name, fun _ ↦ check), …]` defines the runs `X : Runs`. -/
macro doc?:(docComment)? "test_runs " n:ident " := " v:term : command =>
  `(set_option compiler.extract_closed false in $[$doc?]? def $n : LeanVMTests.Runs := $v)

end
end LeanVMTests
