module

import Bridge.SphincsAsm.Statement.BinaryX64
import Bridge.XmssAsm.Statement.BinaryX64

/-!
# Pure Lean linked-ELF verifier CLI for x86-64 leanXMSS (`check-linked-elf-xmss-x64`)

Verifies linked x86-64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`Elf.Binary.Elf64`) and variable-length x86-64 decoder (`Elf.Binary.DecodeX64`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.

Beyond `checkLinkedElfX64`, it rejects a binary that holds a second copy of a proved entry point
(`x64DuplicateCopies`; a wrapper of leanSPHINCS that calls the `sphincs_verify` that a check of the
file against leanSPHINCS's specification finds is no copy) and, unless `--no-require-caller`, a
binary in which no call or jump outside the proved code (direct, or through a GOT slot that is
read-only at run time) reaches each selected wrapper (`xmss_verify` when no wrapper is selected), by
`x64CallersOf`. The caller check is an accident gate, not a proof: a binary can hold a call that
never runs.
-/

namespace CheckLinkedElfXmssX64

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open XmssAsm.Statement.BinaryX64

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
  requireCaller : Bool := true
  entryHints : List (String × Nat) := []
  files : List String := []

def parseAllArgs (args : List String) : Except String CliArgs := do
  let rec go : List String → CliArgs → Except String CliArgs
    | [], acc => pure acc
    | "--no-wrappers" :: rest, acc => go rest { acc with wrappers := .none }
    | "--no-require-caller" :: rest, acc => go rest { acc with requireCaller := false }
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
    throw "usage: check-linked-elf-xmss-x64 [--wrappers all|bool|checked|none] [--no-wrappers] [--no-require-caller] [--entry-hint NAME=ADDR] ELF...\n\
      The caller check (on by default) requires a call or jump from outside the proved code to each selected\n\
      wrapper; it is an accident gate, not a proof."
  pure parsed

/-- The number of core functions, which come first in a specification: the wrappers follow them. -/
def coreCount : Nat := (xmssX64ElfSpecFor .none).codeFns.length

/-- The entry points a binding calls: the selected wrappers, or `xmss_verify` when there is none. -/
def entryNames (spec : X64ElfSpec) : List String :=
  match (spec.codeFns.drop coreCount).map (·.1) with
  | [] => spec.codeFns.take 1 |>.map (·.1)
  | ws => ws

def checkBytes (elfBytes : ByteArray) (wrappers : WrapperMode)
    (entryHints : List (String × Nat)) (requireCaller : Bool) : Except String String := do
  let spec := xmssX64ElfSpecFor wrappers
  let lay ← checkLinkedElfX64 spec elfBytes entryHints
  let elf ← NativeRustc.Binary.Elf64.parse elfBytes
  -- The entry points: `xmss_verify` and the selected wrappers, which follow the core functions.
  -- The other scheme, if the file holds it: its verifier's address and its wrappers' programs.
  let otherNone := SphincsAsm.Statement.BinaryX64.sphincsX64ElfSpecFor .none
  let otherVerifier := match checkLinkedElfX64 otherNone elfBytes entryHints with
    | .ok otherLay => otherLay.codeAddrs.head?
    | .error _ => none
  let otherWrappers := ((SphincsAsm.Statement.BinaryX64.sphincsX64ElfSpecFor .all).codeFns.drop
    otherNone.codeFns.length).map (·.2)
  for (name, copies) in x64DuplicateCopies (spec.codeFns.take 1 ++ spec.codeFns.drop coreCount) elf
      otherWrappers otherVerifier do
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
  pure (String.intercalate "\n" (header :: lines ++ callerLines))

end CheckLinkedElfXmssX64

public def main (args : List String) : IO UInt32 := do
  let cli ← match CheckLinkedElfXmssX64.parseAllArgs args with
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
    match CheckLinkedElfXmssX64.checkBytes bytes cli.wrappers cli.entryHints cli.requireCaller with
    | .ok summary => IO.println s!"{path}: {summary}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      failed := true
  return if failed then 1 else 0
