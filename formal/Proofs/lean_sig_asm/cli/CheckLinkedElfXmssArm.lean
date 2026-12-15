module

import Bridge.SphincsAsm.Statement.BinaryArm
import Bridge.XmssAsm.Statement.BinaryArm

/-!
# Pure Lean linked-ELF verifier CLI for AArch64 leanXMSS (`check-linked-elf-xmss-arm`)

Verifies linked AArch64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`Elf.Binary.Elf64`) and 32-bit scalar AArch64 decoder (`Elf.Binary.DecodeArm`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.

Beyond `checkLinkedElfArm`, it rejects a binary that holds a second copy of a proved entry point
(`armDuplicateCopies`; a wrapper of leanSPHINCS that calls the `sphincs_verify` that a check of the
file against leanSPHINCS's specification finds is no copy) and, unless `--no-require-caller`, a
binary in which no call outside the proved code (`bl`, `b`, or `blr`/`br` through a GOT slot that is
read-only at run time) reaches each selected wrapper (`xmss_verify` when no wrapper is selected), by
`armCallersOf`. The caller check is an accident gate, not a proof: a binary can hold a call that
never runs.
-/

namespace CheckLinkedElfXmssArm

open NativeRustc.Binary.Elf64
open NativeRustc.Binary.Arm
open NativeRustcArm.BinaryBridge
open XmssAsm.Statement.BinaryArm

def parseHexOrDec (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    let digits := (s.drop 2).toString.toList
    if digits.isEmpty then none
    else digits.foldlM (fun acc c =>
      if '0' ≤ c ∧ c ≤ '9' then some (acc * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (acc * 16 + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c ∧ c ≤ 'F' then some (acc * 16 + (c.toNat - 'A'.toNat + 10))
      else none) 0
  else
    s.toNat?

def parseHint (s : String) : Except String (String × Nat) :=
  match s.splitOn "=" with
  | [name, addrStr] =>
    match parseHexOrDec addrStr with
    | some va => pure (name, va)
    | none => throw s!"invalid address in --entry-hint `{s}`"
  | _ => throw s!"expected NAME=ADDR for --entry-hint, got `{s}`"

def parseWrapperMode (s : String) : Except String WrapperMode :=
  match s with
  | "all" => pure .all
  | "bool" => pure .bool
  | "checked" => pure .checked
  | "none" => pure .none
  | _ => throw s!"invalid --wrappers mode `{s}` (expected all|bool|checked|none)"

structure CliArgs where
  wrappers : WrapperMode := .all
  allowAdrpRelax : Bool := false
  requireCaller : Bool := true
  entryHints : List (String × Nat) := []
  files : List String := []

def parseAllArgs (args : List String) : Except String CliArgs := do
  let rec go : List String → CliArgs → Except String CliArgs
    | [], acc => pure acc
    | "--no-wrappers" :: rest, acc => go rest { acc with wrappers := .none }
    | "--no-require-caller" :: rest, acc => go rest { acc with requireCaller := false }
    | "--allow-aarch64-adrp-relax" :: rest, acc => go rest { acc with allowAdrpRelax := true }
    | "--wrappers" :: m :: rest, acc => do
      let wm ← parseWrapperMode m
      go rest { acc with wrappers := wm }
    | "--entry-hint" :: h :: rest, acc => do
      let parsed ← parseHint h
      go rest { acc with entryHints := acc.entryHints ++ [parsed] }
    | arg :: rest, acc =>
      if arg.startsWith "-" then throw s!"unknown option `{arg}`"
      else go rest { acc with files := acc.files ++ [arg] }
  let parsed ← go args {}
  if parsed.files.isEmpty then
    throw "usage: check-linked-elf-xmss-arm [--wrappers all|bool|checked|none] [--no-wrappers] [--allow-aarch64-adrp-relax] [--no-require-caller] [--entry-hint NAME=ADDR] ELF...\n\
      The caller check (on by default) requires a call (`bl`, `b`, or `blr`/`br` through a read-only GOT slot)\n\
      from outside the proved code to each selected wrapper; it is an accident gate, not a proof."
  pure parsed

/-- The number of core functions, which come first in a specification: the wrappers follow them. -/
def coreCount : Nat := (xmssArmElfSpecFor .none).codeFns.length

/-- The entry points a binding calls: the selected wrappers, or `xmss_verify` when there is none. -/
def entryNames (spec : ArmElfSpec) : List String :=
  match (spec.codeFns.drop coreCount).map (·.1) with
  | [] => spec.codeFns.take 1 |>.map (·.1)
  | ws => ws

def checkBytes (elfBytes : ByteArray) (wrappers : WrapperMode)
    (entryHints : List (String × Nat)) (allowAdrpRelax requireCaller : Bool) : Except String String := do
  let spec := xmssArmElfSpecFor wrappers
  let lay ← checkLinkedElfArm spec elfBytes entryHints allowAdrpRelax
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  -- The entry points: `xmss_verify` and the selected wrappers, which follow the core functions.
  -- The other scheme, if the file holds it: its verifier's address and its wrappers' programs.
  let otherNone := SphincsAsm.Statement.BinaryArm.sphincsArmElfSpecFor .none
  let otherVerifier := match checkLinkedElfArm otherNone elfBytes entryHints allowAdrpRelax with
    | .ok otherLay => otherLay.codeAddrs.head?
    | .error _ => none
  let otherWrappers := ((SphincsAsm.Statement.BinaryArm.sphincsArmElfSpecFor .all).codeFns.drop
    otherNone.codeFns.length).map (·.2)
  for (name, copies) in armDuplicateCopies (spec.codeFns.take 1 ++ spec.codeFns.drop coreCount) elf
      otherWrappers otherVerifier do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (spec.codeFns.map fun p => countArmInstrs p.2 * 4)
  let mut callerLines : List String := []
  if requireCaller then
    for name in entryNames spec do
      let some (_, va) := (spec.codeFns.map (·.1)).zip lay.codeAddrs |>.find? (·.1 == name)
        | throw s!"internal: no address for `{name}`"
      match armCallersOf elf va proved with
      | [] => throw s!"no call outside the proved code reaches `{name}` at {hexNat va} (caller check; --no-require-caller turns it off)"
      | callers => callerLines := callerLines ++ [s!"  caller {name}: {callers.map hexNat}"]
  let mut lines : List String := []
  for ((name, _), va) in spec.codeFns.zip lay.codeAddrs do
    lines := lines ++ [s!"  code   {name}: {hexNat va}"]
  for ((lbl, bs), va) in spec.rodataSecs.zip lay.rodataAddrs do
    lines := lines ++ [s!"  rodata {lbl}: {hexNat va} ({bs.length} B)"]
  let totalInsns := (spec.codeFns.map fun p => countArmInstrs p.2).foldl (· + ·) 0
  let relaxNote := if allowAdrpRelax then ", adrp-relax" else ""
  let header := s!"OK aarch64 ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables{relaxNote})"
  pure (String.intercalate "\n" (header :: lines ++ callerLines))

end CheckLinkedElfXmssArm

public def main (args : List String) : IO UInt32 := do
  let cli ← match CheckLinkedElfXmssArm.parseAllArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  let mut failed := false
  for path in cli.files do
    let bytes ← try
        IO.FS.readBinFile path
      catch e =>
        IO.eprintln s!"FAIL {path}: {e}"
        failed := true
        continue
    match CheckLinkedElfXmssArm.checkBytes bytes cli.wrappers cli.entryHints cli.allowAdrpRelax cli.requireCaller with
    | .ok summary => IO.println s!"{path}: {summary}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      failed := true
  return if failed then 1 else 0
