module

/-!
# Tests: the runs, compiled

A check too slow for the interpreter is a run: `test_runs X := [(name, fun _ ↦ check), …]` in its
test module defines `X`, which a `test-runs` executable lists (guest's `test-runs`, executable's
`executable-test-runs`), and runs compiled with `runMain` (check-all runs them after the build).
Each run is evaluated when called, not when the executable starts (`compiler.extract_closed`), so
the executable times it and can run one alone. A closed definition a run's module imports is
evaluated when the executable starts: keep a costly one `noncomputable` where nothing runs it.
-/

namespace SnarkTests

@[expose] public section

/-- A test module's runs: each a name and its check. -/
abbrev Runs := List (String × (Unit → Bool))

/-- `test_runs X := [(name, fun _ ↦ check), …]` defines the runs `X : Runs`. -/
macro doc?:(docComment)? "test_runs " n:ident " := " v:term : command =>
  `(set_option compiler.extract_closed false in $[$doc?]? def $n : SnarkTests.Runs := $v)

/-- Worker threads: a thread reserves address space, and check-all caps it. -/
def workers : Nat := 8

/-- A `test-runs` executable's driver: the runs whose name contains an argument (every run with
none) on `workers` threads, each printed with its time; `0` when every run passes. -/
def runMain (runs : List (String × IO Bool)) (args : List String) : IO UInt32 := do
  let runs := (runs.filter fun (n, _) ↦ args.isEmpty || args.any fun a ↦ (n.splitOn a).length > 1).toArray
  -- Each worker takes the next run not yet taken, so a long run does not hold back the rest.
  let next ← IO.mkRef 0
  let worker : IO (List (Nat × String × Bool × Nat)) := do
    let mut done := []
    repeat
      let i ← next.modifyGet fun i ↦ (i, i + 1)
      let some (n, run) := runs[i]? | break
      let t0 ← IO.monoMsNow
      let ok ← run
      done := (i, n, ok, (← IO.monoMsNow) - t0) :: done
    return done
  let tasks ← (List.range workers).mapM fun _ ↦ IO.asTask (prio := .dedicated) worker
  let mut results : Array (Nat × String × Bool × Nat) := #[]
  for t in tasks do
    results := results ++ (← IO.ofExcept (← IO.wait t))
  let mut failed := 0
  for (_, n, ok, ms) in results.qsort (·.1 < ·.1) do
    IO.println s!"{n}: {if ok then "ok" else "FAILED"} ({ms} ms)"
    if !ok then failed := failed + 1
  IO.println s!"{runs.size - failed} of {runs.size} runs passed"
  return if failed == 0 then 0 else 1

/-- Test modules' runs, by module, as `runMain` takes them: each named `module: run`. -/
def moduleRuns (modules : List (String × Runs)) : List (String × IO Bool) :=
  modules.flatMap fun (m, rs) ↦ rs.map fun (n, f) ↦ (s!"{m}: {n}", IO.lazyPure f)

end
end SnarkTests
