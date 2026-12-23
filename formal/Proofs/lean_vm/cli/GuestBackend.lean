import LeanVM.Guest.Program
import LeanVM.Dsl.Program
import LeanVM.Cli.Generate
import LeanVM.Cli.Names
import LeanVM.Compiler.Invariants
import LeanVM.Compiler.Lines
import LeanVM.Core.Interp
import LeanVMTests.Programs.Basic
import LeanVMTests.Programs.Vm
import LeanVMTests.Programs.Chain
import LeanVMTests.Programs.Snippets
import LeanVMTests.Programs.Fixes

/-!
# `guest-backend`: programs compiled by the Lean back end

Run from `formal/Proofs/lean_vm`.

* `lake exe guest-backend export programs [DIR] [--check]` writes the compiler's test programs
  (`LeanVMTests.Programs.Basic`), the verifiers' fixture program at each of its step counts
  (`Programs.Chain`), the programs of the VM's and the prover's tests (`Programs.Vm`) and those of
  main's front-end fixes (`Programs.Fixes`), each in
  the line format of `crates/isa/src/text.rs`, as `DIR/<name>.txt`, with its public input and
  witness streams as `DIR/<name>.inputs`: what the Rust tests and the benchmark load (`DIR` is
  `crates/prover/lean_vm_core/tests/compiled/` when not given). `export snippets [DIR] [--check]` writes the
  aggregation tests' snippets (`LeanVMTests.Programs.Snippets`: a `main` over the guest's
  functions) to `crates/aggregation/snippets/`. Only the source lines a program marks by hand
  (`B.line`) are written: with the guest's, an edit that moves its lines would change the snippets.
  Each program's compilation is checked against the back end's invariants (`Compiler.invariants`).
* `lake exe guest-backend core NAME` prints the core IR of a function of the guest, and `show NAME` its compiled code.

The guest itself is written by `lake exe guest-artifact` (`cli/GuestArtifact.lean`) and compared with the statement's
program by `lake exe guest-traced --check`.
-/

open LeanVM.Core LeanVM.Compiler LeanVM.Cli

namespace GuestBackend

/-- Compile each program and write it to `DIR/<name>.txt`, and for those marked its public input and
streams to `DIR/<name>.inputs` (`LeanVMTests.Programs.inputsText`), or with `check` fail when a
file differs; `what` names the command that writes them. -/
def exportAll (what : String) (programs : List (LeanVMTests.Programs.TestProgram × Bool))
    (dir : System.FilePath) (check : Bool) : IO UInt32 := do
  let mut failed := false
  let mut files : Array (System.FilePath × String) := #[]
  for (t, inputs) in programs do
    let compiled : Except String _ := do
      let fns ← t.elab
      return (fns, ← invariants (withConstTable (fns.map (·.1))), ← Lines.compileLines fns)
    match compiled with
    | .error e =>
        IO.eprintln s!"{t.name}: {e}"
        failed := true
    | .ok (fns, checks, c, lines) =>
        for (what, ok) in checks do
          unless ok do
            IO.eprintln s!"{t.name}: FAILED: {what}"
            failed := true
        let marked := lines.any fun l => l.file.isEmpty && l.line != 0
        files := files.push (dir / s!"{t.name}.txt",
          render c (fnNames (fns.map (·.1))) ++ if marked then renderLines lines else "")
        if inputs then files := files.push (dir / s!"{t.name}.inputs", LeanVMTests.Programs.inputsText t)
        unless check do
          IO.println s!"{t.name}: {c.code.size} instructions, size {c.size}, main frame {c.mainFrame}"
  let stale ← sync s!"lake exe guest-backend export {what} {dir}" check files.toList
  return if failed then 1 else stale

/-- The test programs, with the inputs they declare, the verifiers' fixture program at each of its step counts, and
the programs of the VM's and the prover's tests, whose tests give their inputs. -/
def testPrograms : List (LeanVMTests.Programs.TestProgram × Bool) :=
  LeanVMTests.Programs.Basic.all.map (·, true) ++
    (LeanVMTests.Programs.Chain.all ++ LeanVMTests.Programs.Vm.all ++
      LeanVMTests.Programs.Fixes.all).map (·, false)

/-- The aggregation tests' snippets. -/
def snippets : List (LeanVMTests.Programs.TestProgram × Bool) := LeanVMTests.Programs.Snippets.all.map (·, false)

/-- The guest's traced functions. -/
def guest : IO (List TracedFn) := do
  return (← IO.ofExcept (LeanVM.Dsl.Program.assemble LeanVM.Guest.Program.program)).map (·.1)

/-- A function's core IR. -/
def core (name : String) : IO UInt32 := do
  let some f := (← guest).find? (·.name == name) | do IO.eprintln s!"no function {name}"; return 1
  IO.println (Interp.showFn f.core)
  return 0

/-- A function's compiled code. -/
def «show» (name : String) : IO UInt32 := do
  let P ← guest
  let c ← IO.ofExcept (compileTraced P)
  let some (_, entry, len) := c.fns.find? (fnNames P ·.1 == name) | do IO.eprintln s!"no function {name}"; return 1
  for k in List.range len do IO.println s!"{k}: {showOp (c.code.getD (entry + k) .padding)}"
  return 0

end GuestBackend

open GuestBackend in
def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  match args.filter (· != "--check") with
  | ["export", "programs"] => exportAll "programs" testPrograms "../../../crates/prover/lean_vm_core/tests/compiled" check
  | ["export", "snippets"] => exportAll "snippets" snippets "../../../crates/aggregation/snippets" check
  | ["export", "programs", dir] => exportAll "programs" testPrograms dir check
  | ["export", "snippets", dir] => exportAll "snippets" snippets dir check
  | ["core", name] => core name
  | ["show", name] => «show» name
  | _ =>
      IO.eprintln "usage: guest-backend export programs|snippets [DIR] [--check] | core NAME | show NAME"
      return 2
