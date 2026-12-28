module

import Bridge.VmAsm.Statement.BinaryX64
import Lean.Data.Json

/-!
# Pure Lean linked-ELF verifier CLI for the x86-64 leanVM verifier (`check-linked-elf-vm-x64`)

Verifies linked x86-64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`Elf.Binary.Elf64`) and variable-length x86-64 decoder (`Elf.Binary.DecodeX64`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.

Beyond `checkLinkedElfX64`, it rejects a binary that holds a second copy of the proved entry point
(`x64DuplicateCopies`) and, unless `--no-require-caller`, a binary in which no call or jump outside
the proved code (direct, or through a GOT slot that is read-only at run time) reaches
the entry `leanvm_verify`, by `x64CallersOf`. The caller check is an accident gate, not a proof: a binary can hold a call that
never runs.
-/

namespace CheckLinkedElfVmX64

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open VmAsm.Statement.BinaryX64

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

structure CliArgs where
  requireCaller : Bool := true
  entryHints : List (String × Nat) := []
  layoutJson : Option System.FilePath := none
  files : List String := []

def parseAllArgs (args : List String) : Except String CliArgs := do
  let rec go : List String → CliArgs → Except String CliArgs
    | [], acc => pure acc
    | "--no-require-caller" :: rest, acc => go rest { acc with requireCaller := false }
    | "--entry-hint" :: h :: rest, acc => do
      let parsed ← parseHint h
      go rest { acc with entryHints := acc.entryHints ++ [parsed] }
    | "--layout-json" :: output :: rest, acc =>
      go rest { acc with layoutJson := some (System.FilePath.mk output) }
    | arg :: rest, acc =>
      if arg.startsWith "-" then throw s!"unknown option `{arg}`"
      else go rest { acc with files := acc.files ++ [arg] }
  let parsed ← go args {}
  if parsed.files.isEmpty then
    throw "usage: check-linked-elf-vm-x64 [--no-require-caller] [--entry-hint NAME=ADDR] [--layout-json PATH] ELF...\n\
      The caller check (on by default) requires a call or jump from outside the proved code to\n\
      leanvm_verify; it is an accident gate, not a proof."
  if parsed.layoutJson.isSome && parsed.files.length != 1 then
    throw "--layout-json requires exactly one ELF"
  pure parsed

/-- The entry point a binding calls: `leanvm_verify`, the first function. -/
def entryNames (spec : X64ElfSpec) : List String := spec.codeFns.take 1 |>.map (·.1)

def checkBytes (elfBytes : ByteArray) (entryHints : List (String × Nat)) (requireCaller : Bool) :
    Except String (String × X64ElfLayout) := do
  let spec := vmX64ElfSpec
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  let aliases := [("leanvm_verify", bindingsEntryName), ("memcpy", "__leanvm_proved_vm_memcpy"),
    ("memset", "__leanvm_proved_vm_memset")]
  let entryHints := aliases.foldl (fun hints (name, localName) =>
    if hints.any (·.1 == name) then hints
    else match elf.findSym localName with
      | some sym => (name, sym.value) :: hints
      | none => hints) entryHints
  let lay ← checkLinkedElfX64 spec elfBytes entryHints
  -- The entry point: `leanvm_verify`, the first function.
  for (name, copies) in x64DuplicateCopies (spec.codeFns.take 1) elf do
    throw s!"{copies.length} copies of proved function `{name}` at {copies.map hexNat}"
  let proved := lay.codeAddrs.zip (lay.instrSizes.map fun szs => szs.foldl (· + ·) 0)
  let mut callerLines : List String := []
  if requireCaller then
    for name in entryNames spec do
      let some (_, va) := (spec.codeFns.map (·.1)).zip lay.codeAddrs |>.find? (·.1 == name)
        | throw s!"internal: no address for `{name}`"
      match x64CallersOf elf va proved with
      | [] => throw s!"no call or jump outside the proved code reaches `{name}` at {hexNat va} (caller check; --no-require-caller turns it off)"
      | callers => callerLines := callerLines ++ [s!"  caller {name}: {callers.map hexNat}"]
  let mut lines : List String := []
  for ((name, _), va) in spec.codeFns.zip lay.codeAddrs do
    lines := lines ++ [s!"  code   {name}: {hexNat va}"]
  for ((lbl, bs), va) in spec.rodataSecs.zip lay.rodataAddrs do
    lines := lines ++ [s!"  rodata {lbl}: {hexNat va} ({bs.length} B)"]
  for sym in spec.gotSyms do
    let slotStr := match lay.lookupGot sym with
      | some va => hexNat va
      | none => "<none>"
    lines := lines ++ [s!"  got    {sym}: {slotStr}"]
  let totalInsns := (lay.instrSizes.map List.length).foldl (· + ·) 0
  let header := s!"OK x86_64 ({spec.codeFns.length} functions, {totalInsns} instructions, {spec.rodataSecs.length} rodata tables, {spec.gotSyms.length} GOT slots)"
  pure (String.intercalate "\n" (header :: lines ++ callerLines), lay)

/-- The accepted layout in specification order, for constructing a live `Host` witness. -/
def layoutJson (lay : X64ElfLayout) : Lean.Json :=
  Lean.Json.mkObj [
    ("codeAddrs", Lean.toJson lay.codeAddrs),
    ("instrSizes", Lean.toJson lay.instrSizes),
    ("rodataAddrs", Lean.toJson lay.rodataAddrs),
    ("gotAddrs", .arr (lay.gotAddrs.toArray.map fun (name, addr) =>
      .arr #[Lean.toJson name, Lean.toJson addr]))]

end CheckLinkedElfVmX64

public def main (args : List String) : IO UInt32 := do
  let cli ← match CheckLinkedElfVmX64.parseAllArgs args with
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
    match CheckLinkedElfVmX64.checkBytes bytes cli.entryHints cli.requireCaller with
    | .ok (summary, lay) =>
      if let some output := cli.layoutJson then
        try IO.FS.writeFile output (CheckLinkedElfVmX64.layoutJson lay).compress
        catch e =>
          IO.eprintln s!"FAIL {output}: {e}"
          return 1
      IO.println s!"{path}: {summary}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      failed := true
  return if failed then 1 else 0
