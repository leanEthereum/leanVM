import LeanVM.Core.Interp
import LeanVMTests.Programs.Sources
import LeanVMTests.Runs

/-!
# The compiler's test programs, run

Every program of `LeanVMTests.Programs.basic`, which the Rust prover proves and verifies on the
public input it declares, runs in the interpreter on its core IR with that public input and its
streams; changing the first public word makes every program that publishes one fail. These checks,
and those of the modules importing this one, read the programs: they are `test-runs`' (`fileRuns`).
-/

open LeanVM.Parameters LeanVM.Core LeanVM.Core.Interp LeanVMTests.Programs

namespace LeanVMTests.Programs.Run

/-- `g^i ↦ i` below `2^14`, the interpreter's discrete logarithm. -/
def logs : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := {}
  let mut x : K := 1
  for i in List.range (2 ^ 14) do
    m := m.insert (keyOf x) i
    x := x * g
  return m

/-- Whether `t`'s `main` runs on the inputs `i`. -/
def passes (t : TestProgram) (i : Inputs) : IO Bool := do
  let fns ← t.expand
  let pi := i.publicInput
  let cfg : Cfg := {
    program := fns.map (·.1.core),
    initMem := fun a => if a == gpowK 0 then pi[0]? else if a == gpowK 1 then pi[1]? else none,
    dlog := fun a => logs[keyOf a]?,
    streams := i.streams }
  return (run cfg 1 []).toBool

/-- Fails, naming `what`, unless `b`. -/
def check (what : String) (b : Bool) : IO Unit :=
  unless b do throw (IO.userError s!"failed: {what}")

/-- The programs, counted and run. -/
def fileRuns : FileRuns := [
  -- The twelve test programs, the fixture program at six step counts, the VM's twenty-six programs, `keccak_steps`
  -- at five counts among them.
  ("the counts", do check "the counts" ((← basic).length = 12 && chain.length = 6 && (← vm).length = 26)),
  ("every test program runs, and fails on another public input", do
    for t in ← basic do
      let i ← t.inputs
      check s!"{t.name} runs" (← passes t i)
      check s!"{t.name} fails on another public input"
        !(← passes t { i with publicInput := [i.publicInput[0]! + 1, i.publicInput[1]!] }))]

end LeanVMTests.Programs.Run
