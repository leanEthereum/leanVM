import LeanVM.Frontend.Load
import LeanVM.Compiler.Lines
import Statement.Keccak
import Statement.LeanVmVerifier
import Statement.Verifier.Lib

/-!
# `guest-artifact`: the guest the Rust prover loads

Run from `lean_vm`.

* `lake exe guest-artifact FILE` reads and expands the guest (`Frontend.loadGuest`,
  `guests/lean_ethereum.py` at the placeholders `guest-export --placeholders K` wrote,
  `Frontend.guestPlaceholders`), compiles it with
  `Compiler.compileTraced` and writes `FILE`, the repository's `guests/lean_ethereum.compiled`: an
  `input` line, the digest of what it was compiled from (`inputDigest`); an `iv` line, the
  program's Fiat-Shamir IV (`fiatShamirIv` of its `bytecodeWords`, the statement's
  `deployedIv`); then the program in the line format of `crates/isa/src/text.rs`
  (`Compiler.render`), and the guest's file and line of each instruction (`P` and `L` lines,
  `Compiler.renderLines`, from the line pass `Compiler.Lines.compileLines`).
  `crates/aggregation/src/guest.rs` loads it and checks both header lines against what it
  compiles and proves.
* With `--check` it writes nothing and fails when `FILE` differs.

The input digest is Keccak-256 of the digests of the guest's source and of the placeholders' text,
as `guest.rs`'s `input_digest` computes it from the source it includes and
its own placeholders: so the prover refuses an artefact compiled from another source, or at other
placeholders.

The guest is compiled at the fixed point on its own size: its placeholders are computed for a log
size, and the program must have that many slots. When it does not, nothing is written or checked,
the program's log size is printed as `log size N`, and the exit code is `3`;
`scripts/guest-artifact` then exports the placeholders at that size and runs this again.
-/

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Guest
  LeanVM.Compiler

namespace GuestArtifact

/-- Bytes as lowercase hexadecimal, two digits each. -/
def hex (bytes : List UInt8) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

/-- The input digest of the guest's source `src` at the placeholders `p`: Keccak-256 of the two texts' digests. -/
def inputDigest (src : ByteArray) (p : Frontend.Placeholders) : String :=
  let digest (bytes : List UInt8) := KeccakHash.digestBytes (KeccakHash.keccak256 bytes)
  hex (digest (digest src.toList ++ digest p.text.toUTF8.toList))

/-- The Fiat-Shamir IV of the program of `2^logSize` slots holding `c`'s code, padded. -/
def iv (c : Assembled) (logSize : Nat) (h : logSize ≤ maxLogBytecode) : Digest256 :=
  let code : Array LeanIsaInstruction := Array.ofFn fun i : Fin (2 ^ logSize) ↦
    (c.code.getD i.val .padding).toLeanIsaInstruction
  fiatShamirIv (bytecodeWords ⟨logSize, h, fun i ↦ code[i.val]'(by simp [code])⟩)

/-- A file's text, `""` when there is none. -/
def readOr (file : String) : IO String := do
  if ← System.FilePath.pathExists file then IO.FS.readFile file else pure ""

def run (file : String) (checkOnly : Bool) : IO UInt32 := do
  let placeholders ← Frontend.guestPlaceholders
  let fns ← Frontend.loadGuest
  let (c, lines) ← match Lines.compileLines fns with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"the guest does not compile: {e}")
  let logSize := c.size.log2
  if c.size != 2 ^ placeholders.bytecodeLog then
    IO.println s!"log size {logSize}"
    IO.eprintln s!"not at the fixed point: compiled with the placeholders at 2^{placeholders.bytecodeLog}, \
      the guest has {c.size} slots; export the placeholders at {logSize} (`scripts/guest-artifact` does)"
    return 3
  if h : logSize > maxLogBytecode then
    throw (IO.userError s!"the guest's {c.size} slots exceed the ISA's")
  else
  let src ← IO.FS.readBinFile (Frontend.repoPath Frontend.guestFile)
  let text := s!"input {inputDigest src placeholders}\n\
    iv {hex (KeccakHash.digestBytes (iv c logSize (Nat.le_of_not_gt h)))}\n" ++ render c ++ renderLines lines
  if checkOnly then
    if (← readOr file) == text then
      IO.println s!"{file} is current"
      return 0
    IO.eprintln s!"{file} is stale: run `scripts/guest-artifact`"
    return 1
  -- Unchanged, it is not written again: a build that watches it (`crates/aggregation/build.rs`) reruns only on a change.
  if (← readOr file) != text then IO.FS.writeFile file text
  IO.println s!"{file}: {c.code.size} instructions in {c.fns.size} functions, size 2^{logSize}, \
    main frame {c.mainFrame}"
  return 0

end GuestArtifact

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] => GuestArtifact.run file false
  | [file, "--check"] => GuestArtifact.run file true
  | _ =>
      IO.eprintln "usage: guest-artifact FILE [--check]"
      return 2
