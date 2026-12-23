import LeanVM.Guest.Program
import LeanVM.Dsl.Program
import LeanVM.Guest.Data.Placeholders
import LeanVM.Compiler.Lines
import LeanVM.Compiler.Text
import LeanVM.Cli.Names
import Spec.Keccak
import Spec.LeanIsa
import Fast.Keccak

/-!
# `guest-artifact`: the guest the Rust prover loads

Run from `formal/Proofs/lean_vm`.

* `lake exe guest-artifact FILE` elaborates the guest (the program list
  `LeanVM.Guest.Program.program`, `Dsl.Program.assemble`, its constants read from the placeholders
  at `Placeholders.bytecodeLog`), compiles it with `Compiler.compileTraced` and writes `FILE`, the
  repository's `guests/lean_ethereum.compiled`: a `placeholders` line, the digest of those it was
  compiled at (`Placeholders.digest`); then the program in the line format of
  `crates/isa/src/text.rs` (`Compiler.render`, each function named as the front end names it,
  `Cli.fnNames`), and the guest's file and line of each instruction
  (`P` and `L` lines, `Compiler.renderLines`, from the line pass `Compiler.Lines.compileLines`).
  `crates/aggregation/src/guest.rs` loads it.
* `lake exe guest-artifact FILE --digest DIGEST` also writes `DIGEST`, the repository's committed
  `guests/lean_ethereum.digest`: Keccak-256 of `FILE`'s bytes, in hexadecimal. `guest.rs` loads no other file, and
  `crates/aggregation/build.rs` downloads that one without Lean. `scripts/regen-guest.sh` passes it,
  `build.rs` does not, so a build after a change to the guest that was not regenerated refuses the artefact.
* With `--check` it writes nothing and fails when `FILE` (or `DIGEST`) differs.

The guest is compiled at the fixed point on its own size: its placeholders are computed for a log
size, and the program must have that many slots. When it does not, nothing is written or checked,
the program's log size is printed as `log size N`, and the exit code is `3`;
`scripts/guest-artifact` then exports the placeholders at that size and runs this again.
-/

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Guest LeanVM.Compiler LeanVM.Cli

namespace GuestArtifact

/-- A digest in lowercase hexadecimal. -/
def hex (d : Digest256) : String :=
  String.ofList ((KeccakHash.digestBytes d).flatMap fun b => [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar])

/-- A file's text, `""` when there is none. -/
def readOr (file : String) : IO String := do
  if ← System.FilePath.pathExists file then IO.FS.readFile file else pure ""

def run (file : String) (digestFile : Option String) (checkOnly : Bool) : IO UInt32 := do
  let fns ← match LeanVM.Dsl.Program.assemble LeanVM.Guest.Program.program with
    | .ok fns => pure fns
    | .error e => throw (IO.userError s!"the guest does not elaborate: {e}")
  let (c, lines) ← match Lines.compileLines fns with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"the guest does not compile: {e}")
  let logSize := c.size.log2
  if c.size != 2 ^ Placeholders.bytecodeLog then
    IO.println s!"log size {logSize}"
    IO.eprintln s!"not at the fixed point: compiled with the placeholders at 2^{Placeholders.bytecodeLog}, \
      the guest has {c.size} slots; export the placeholders at {logSize} (`scripts/guest-artifact` does)"
    return 3
  if logSize > maxLogBytecode then
    throw (IO.userError s!"the guest's {c.size} slots exceed the ISA's")
  let text := s!"placeholders {Placeholders.digest}\n" ++ render c (fnNames (fns.map (·.1))) ++ renderLines lines
  let outputs := (file, text) :: digestFile.toList.map (·, hex (KeccakHash.keccak256 text.toUTF8.toList) ++ "\n")
  if checkOnly then
    let mut ok := true
    for (path, t) in outputs do
      if (← readOr path) == t then IO.println s!"{path} is current"
      else
        IO.eprintln s!"{path} is stale: run `scripts/guest-artifact --digest`"
        ok := false
    return if ok then 0 else 1
  -- Unchanged, nothing is written again: a build that watches it (`crates/aggregation/build.rs`) reruns only on a change.
  for (path, t) in outputs do
    if (← readOr path) != t then
      -- whole at once: another build may read it
      IO.FS.writeFile (path ++ ".tmp") t
      IO.FS.rename (path ++ ".tmp") path
  IO.println s!"{file}: {c.code.size} instructions in {c.fns.size} functions, size 2^{logSize}, \
    main frame {c.mainFrame}"
  return 0

end GuestArtifact

def main (args : List String) : IO UInt32 := do
  let checkOnly := args.contains "--check"
  match args.filter (· != "--check") with
  | [file] => GuestArtifact.run file none checkOnly
  | [file, "--digest", digest] => GuestArtifact.run file (some digest) checkOnly
  | _ =>
      IO.eprintln "usage: guest-artifact FILE [--digest DIGEST] [--check]"
      return 2
