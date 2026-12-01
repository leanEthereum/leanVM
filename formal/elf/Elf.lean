module

public import Elf.MultiLayout
public import Elf.ReadRegions
public import Elf.ElfWitness
public import RustcIngest.Core
public import RustcIngest.Command
public import RustcIngest.Generate

/-!
# Architecture-independent multi-section ELF and ingestion infrastructure

Shared types for multi-section ELF verification packages over Kraken:
- `Elf.MultiLayout`, `Elf.ReadRegions`, `Elf.ElfWitness`: multi-section executable layouts
  and concrete witness bridge types.
- `RustcIngest.{Core,Command,Generate}`: assembly ingestion core.

Architecture-specific roots live in `Elf.X64` and `Elf.Arm` because Kraken's x86-64 and AArch64
syntax modules declare overlapping root names and cannot be imported in the same module.
-/
