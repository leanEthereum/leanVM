import Spec.Prover.Execute
import LeanVM.Prover.Fast.Prover
import LeanVM.Protocol.Verifier
import LeanVM.Cli.Common
import LeanVM.Cli.Execute
import LeanVM.Prover.Advice

-- The statement's definitions and the executable's own code that calls them, compiled with the copies.
fast_copy_modules Spec Security LeanVM.Cli LeanVM.Prover.Advice

/-!
# `leanvm-execute`: the statement's executor against the Rust's

`lake exe leanvm-execute <case dir>...` reads, from each case directory
(`scripts/export-prover-traces-rust.sh` writes them), `bytecode.bin`, `public_input.bin` and
`advice.txt` (`CompiledProgram::export_hints`, `crates/isa/src/export_hints.rs`), runs
`LeanVM.Prover.Exec.execute`, and compares its execution with the Rust interpreter's, `memory.bin`
and `trace.txt`: the memory's size, every cell and the step count. It prints each case's time and
exits with `1` if a case differs or fails. A case whose `bytecode.bin` is the previous case's, byte
for byte (the guest's cases), reuses its decoded program and the executor's decoding of its
instructions (`executeWith`, `execute_eq`).
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.Exec LeanVM.Protocol.Verifier LeanVM.Cli

namespace LeanvmExecute

/-- A word as `limb 2:limb 1:limb 0` in hex. -/
def hexWord (v : E) : String :=
  let hex (i : Fin 3) := String.ofList (Nat.toDigits 16 (v.limb i).lane.toNat)
  s!"{hex 2}:{hex 1}:{hex 0}"

def describe : Fault → String
  | .conflict c had new => s!"write-once conflict at cell {c}: had {hexWord had}, new {hexWord new}"
  | .unwrittenRead c => s!"read of unwritten cell {c}"
  | .wildPointer _ => "wild pointer"
  | .notInK what _ => s!"{what} is not in K"
  | .notAGPower what _ => s!"{what} is not a g-power in range"
  | .backSolveThroughZero => "back-solve through zero"
  | .witness p => p
  | .outOfMemory => "out of memory"
  | .haltOutsideMain fp => s!"halt outside main (fp {fp})"
  | .stepLimit => "step limit"
  | .badInstruction => "instruction does not decode"
  | .keccakInput => "KECCAK: a word holds a bit past the bytes its layout gives it"

/-- The program a bytecode file decodes to, `decodeProgram` of its words. -/
def programOf (bytes : ByteArray) : IO LeanIsaProgram := do
  let some words := wordsOfBytes bytes | throw (IO.userError "bad bytecode")
  IO.ofExcept (decodeProgram words)

/-- A program and the executor's decoding of its instructions (`opsOf`). -/
abbrev Decoded := LeanIsaProgram × Except (ℕ × Fault) (List Op)

/-- One case: `true` when the executions agree. `last` holds the previous case's bytecode and
program. -/
def runCase (last : IO.Ref (Option (ByteArray × Decoded))) (dir : String) : IO Bool := do
  let read := fun (p : String) => do return (← IO.FS.readBinFile (dir ++ "/" ++ p)).toList
  let bytes ← IO.FS.readBinFile (dir ++ "/bytecode.bin")
  let decoded : Decoded ← match ← last.get with
    | some (previous, decoded) =>
      if previous.data == bytes.data then pure decoded
      else do let prog ← programOf bytes; pure (prog, opsOf prog)
    | none => do let prog ← programOf bytes; pure (prog, opsOf prog)
  last.set (some (bytes, decoded))
  let (prog, ops) := decoded
  let some digest := decodeDigest (← read "public_input.bin")
    | throw (IO.userError "bad public input")
  let input : PublicInput := ⟨fun i ↦ K.ofLane digest[i]⟩
  let adv ← IO.ofExcept (parseAdvice (← IO.FS.readFile (dir ++ "/advice.txt")))
  let some mem := scalarsOfBytes (← IO.FS.readBinFile (dir ++ "/memory.bin"))
    | throw (IO.userError "bad memory")
  let nums := ((← IO.FS.readFile (dir ++ "/trace.txt")).trimAscii.toString.splitOn " ").filterMap
    String.toNat?
  let [κ, steps, _] := nums | throw (IO.userError "bad trace.txt")
  let start ← IO.monoMsNow
  match executeWith ops prog input adv with
  | .error (pc, f) =>
    IO.println s!"{dir}: FAIL at pc {pc}: {describe f}"
    return false
  | .ok t =>
    let stop ← IO.monoMsNow
    let mut diff : Option ℕ := none
    if h : t.logMemorySize = κ then
      for h' : i in [0:2 ^ κ] do
        if t.memory ⟨i, h ▸ h'.upper⟩ ≠ mem.getD i 0 then
          diff := some i
          break
    let ok := t.logMemorySize = κ ∧ t.stepCount = steps ∧ diff.isNone
    IO.println s!"{dir}: {if ok then "OK" else "DIFFERS"}: {t.stepCount} steps (Rust {steps}), \
      2^{t.logMemorySize} cells (Rust 2^{κ}){(diff.map (s!", first differing cell {·}")).getD ""}, \
      {(stop - start).toFloat / 1000} s"
    return ok

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: leanvm-execute <case dir>..."
    return 2
  let last ← IO.mkRef none
  let mut ok := true
  for dir in args do
    ok := (← runCase last dir) && ok
  return if ok then 0 else 1

end LeanvmExecute

def main (args : List String) : IO UInt32 := LeanvmExecute.main args
