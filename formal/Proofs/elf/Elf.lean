module

public import Bridge.Elf.ReadRegions
public import Elf.MemMono
public import Bridge.Elf.ElfWitness
public import Bridge.Elf.Binary.Elf64
public import Bridge.Elf.Infix
public import Bridge.RustcIngest.Core
public import Bridge.RustcIngest.Command
public import RustcIngest.Generate

/-!
# Architecture-independent ELF layout and ingestion infrastructure

Shared types for ELF verification packages over Kraken:
- `Elf.ReadRegions`, `Elf.ElfWitness`: memory confinement regions and single-`Host` flat ELF
  layout witness bridge (sorting non-overlapping sections by virtual address with `.word` gap
  fillers).
- `Elf.Infix`: where a list sits in a concatenation, for the generated code modules.
- `Elf.MemMono`: data memory that only grows (`MemSub`) and a frame (`MemFrame`), which
  `Elf.X64.Frame` and `Elf.Arm.Frame` lift through Kraken's semantics.
- `RustcIngest.{Core,Command,Generate}`: assembly ingestion core.

Architecture-specific roots live in `Elf.X64` and `Elf.Arm` because Kraken's x86-64 and AArch64
syntax modules declare overlapping root names and cannot be imported in the same module.
-/
