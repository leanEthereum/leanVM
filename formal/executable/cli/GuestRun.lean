import Executable.Statement.LeanVmGuestProver
import Guest.Bytecode
import Guest.Cli.GuestCase
import Executable.Statement.Prover.Prove
import Executable.Prover.Fast.Guest
import Zkvm.Facts.Verifier
import Executable.Cli.Execute

/-!
# `guest-run`: the guest's prover in Lean, from a node's statement and witness

`lake exe guest-run [--rust DIR] [--prove | --prove-case NAME...] <case>...` reads cases written by the exporter's test
`guest_diff` (`scripts/guest-export`, format `leanvm-guest-diff 5`: a real aggregation's seed,
statement and witness) and, from the statement and the witness alone, runs the statement's
witness generation and prover (`Guest/Statement/LeanVmGuestAdvice.lean`, `LeanVmGuestProver.lean`) on the guest program, as
`guestArray` (equal to `guestProgram`, its instructions read from an array):

* checks that the case's seed is the deployed one (`deployedSeed guestProgram`), the seed the end
  theorem's prover runs at;
* runs the guest (`LeanVM.Guest.guestExecution`: the honest streams, the compiler's hints, the
  statement's executor);
* with `--rust DIR`, compares the execution with the Rust interpreter's, `DIR/<case>/memory.bin`
  and `trace.txt` (`LEANVM_GUEST_EXEC=DIR` on the exporter writes them): the memory's size, every
  cell and the step count;
* with `--prove`, on every case, or with `--prove-case NAME` on the case `NAME` (the option repeated
  for several), runs the guest's prover end to end (`LeanVM.Guest.guestProve`, at inverse rate `2`,
  its `prove` compiled as `leanvm-prove` runs it) and verifies the proof with the deployed verifier
  (`Verifier.verify`) on the guest's bytecode and the statement's digest.

It prints each stage's time and exits with `1` if a stage fails or differs. The guest's bytecode
words, seed and decoded instructions are computed once (`guestExecutionWith`, equal to
`guestExecution` by `guestExecution_eq`), and a case's proof is made from the execution already
checked (`guestProve_eq`), so one run on every case, the cases to prove named, does each stage once.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest LeanVM.Cli.GuestCase

namespace GuestRun

/-- `guestExecution`, the guest's bytecode words, seed and decoded instructions given, so that a
run on several cases computes them once. -/
def guestExecutionWith (bytecode : List K) (seed : Digest256)
    (ops : Except (ℕ × LeanVM.Prover.Exec.Fault) (List LeanVM.Prover.Exec.Op))
    (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) :
    Except (ℕ × LeanVM.Prover.Exec.Fault) (Execution guest) :=
  LeanVM.Cli.executeWith ops guest (PublicInput.ofDigest (statementDigest seed s))
    (guestAdvice bytecode seed s w)

theorem guestExecution_eq (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) :
    guestExecution guest s w =
      guestExecutionWith (LeanVM.bytecodeWords guest) (deployedSeed guest) (LeanVM.Cli.opsOf guest)
        guest s w := by
  simp only [guestExecution, guestExecutionWith, LeanVM.Cli.execute_eq]

/-- `guestProve` on a node whose execution is `t`: the honest prover on `t`. -/
theorem guestProve_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (guest : LeanIsaProgram) (s : NodeStatement) (w : NodeWitness) (ρ fuel : ℕ)
    (t : Execution guest) (h : guestExecution guest s w = .ok t) :
    guestProve π guest s w ρ fuel =
      LeanVM.Prover.prove π guest (PublicInput.ofDigest (statementDigest (deployedSeed guest) s)) t
        ρ fuel := by
  rw [guestProve, h]

def timed {α : Type} (f : Unit → α) : IO (α × Float) := do
  let start ← IO.monoMsNow
  let a := f ()
  return (a, ((← IO.monoMsNow) - start).toFloat / 1000)

/-- The first cell where the execution differs from the Rust's in `dir`, or a size or step mismatch. -/
def compare {prog : LeanIsaProgram} (t : Execution prog) (dir : String) : IO (Option String) := do
  let some mem := LeanVM.Cli.scalarsOfBytes (← IO.FS.readBinFile (dir ++ "/memory.bin"))
    | return some "bad memory.bin"
  let nums := ((← IO.FS.readFile (dir ++ "/trace.txt")).trimAscii.toString.splitOn " ").filterMap
    String.toNat?
  let [κ, steps, _] := nums | return some "bad trace.txt"
  if h : t.logMemorySize = κ then
    if t.stepCount ≠ steps then return some s!"{t.stepCount} steps, Rust {steps}"
    for h' : i in [0:2 ^ κ] do
      if t.memory ⟨i, h ▸ h'.upper⟩ ≠ mem.getD i 0 then return some s!"cell {i} differs"
    return none
  else return some s!"2^{t.logMemorySize} cells, Rust 2^{κ}"

def main (args : List String) : IO UInt32 := do
  -- `--prove` proves every case, `--prove-case NAME` the cases named
  let rec parse : List String → Option String → List String → List String →
      Option (Option String × List String × List String)
    | "--rust" :: d :: rest, _, ns, cs => parse rest (some d) ns cs
    | "--prove" :: rest, r, ns, cs => parse rest r ns cs
    | "--prove-case" :: n :: rest, r, ns, cs => parse rest r (ns ++ [n]) cs
    | c :: rest, r, ns, cs => if c.startsWith "--" then none else parse rest r ns (cs ++ [c])
    | [], r, ns, cs => some (r, ns, cs)
  let usage := "usage: guest-run [--rust DIR] [--prove | --prove-case NAME...] <case>..."
  let some (rust, proveNames, cases) := parse args none [] [] | do IO.eprintln usage; return 2
  if cases.isEmpty then IO.eprintln usage; return 2
  let proveAll := args.contains "--prove"
  let bytecode := LeanVM.bytecodeWords guestArray
  -- `deployedSeed guestArray` unfolded, its bytecode words the ones above
  let seed : Digest256 := fiatShamirIv bytecode
  let ops := LeanVM.Cli.opsOf guestArray
  let mut ok := true
  let mut named : List String := []
  for path in cases do
    let c ← readCase path
    named := c.name :: named
    let prove := proveAll || proveNames.contains c.name
    if c.seed != seed then
      IO.println s!"{c.name}: FAIL: the seed is not deployedSeed guestProgram"
      ok := false
      continue
    let digest := statementDigest c.seed c.statement
    let (r, time) ← timed fun _ => guestExecutionWith bytecode seed ops guestArray c.statement c.witness
    match r with
    | .error (pc, _) =>
      IO.println s!"{c.name}: FAIL: the guest stops at pc {pc} ({time} s)"
      ok := false
    | .ok t =>
      IO.println s!"{c.name}: executed, {t.stepCount} steps, 2^{t.logMemorySize} cells ({time} s)"
      if let some dir := rust then
        match ← compare t (dir ++ "/" ++ c.name) with
        | none => IO.println s!"  as the Rust interpreter's: ok"
        | some d => IO.println s!"  as the Rust interpreter's: DIFFERS: {d}"; ok := false
      if prove then
        let (π, time) ← timed fun _ =>
          LeanVM.Prover.prove (m := Id) keccakF1600 guestArray (PublicInput.ofDigest digest) t 2 (2 ^ 64)
        match π with
        | none => IO.println s!"  proved: FAIL, no proof ({time} s)"; ok := false
        | some π =>
          IO.println s!"  proved: {π.stream.length} scalars ({time} s)"
          let (v, time) ← timed fun _ => Verifier.verify bytecode digest π
          IO.println s!"  verified: {if v then "accepted" else "REJECTED"} ({time} s)"
          ok := ok && v
    (← IO.getStdout).flush
  -- a `--prove-case` naming no case would prove nothing
  for n in proveNames do
    if !named.contains n then
      IO.println s!"{n}: FAIL: no such case to prove"
      ok := false
  return if ok then 0 else 1

end GuestRun

def main (args : List String) : IO UInt32 := GuestRun.main args
