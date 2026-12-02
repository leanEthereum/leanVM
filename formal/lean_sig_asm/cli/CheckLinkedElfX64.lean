module

import SphincsAsm.Statement.BinaryX64

/-!
# Pure Lean linked-ELF verifier CLI for x86-64 (`check-linked-elf-x64`)

Verifies linked x86-64 ELF binaries directly from raw bytes using the pure Lean ELF64 parser
(`Elf.Binary.Elf64`) and variable-length x86-64 decoder (`Elf.Binary.DecodeX64`).
Zero invocations of `clang`, `ld`, `objdump`, or `.s` text parsing.
-/

namespace CheckLinkedElfX64

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open SphincsAsm.Statement.BinaryX64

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
  entryHints : List (String × Nat) := []
  files : List String := []

def parseAllArgs (args : List String) : Except String CliArgs := do
  let rec go : List String → CliArgs → Except String CliArgs
    | [], acc => pure acc
    | "--no-wrappers" :: rest, acc => go rest { acc with wrappers := .none }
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
    throw "usage: check-linked-elf-x64 [--wrappers all|bool|checked|none] [--no-wrappers] [--entry-hint NAME=ADDR] ELF..."
  pure parsed

def checkBytes (elfBytes : ByteArray) (wrappers : WrapperMode)
    (entryHints : List (String × Nat)) : Except String String := do
  let spec := sphincsX64ElfSpecFor wrappers
  let lay ← checkLinkedElfX64 spec elfBytes entryHints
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
  pure (String.intercalate "\n" (header :: lines))

end CheckLinkedElfX64

public def main (args : List String) : IO UInt32 := do
  let cli ← match CheckLinkedElfX64.parseAllArgs args with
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
    match CheckLinkedElfX64.checkBytes bytes cli.wrappers cli.entryHints with
    | .ok summary => IO.println s!"{path}: {summary}"
    | .error msg =>
      IO.eprintln s!"FAIL {path}: {msg}"
      failed := true
  return if failed then 1 else 0
