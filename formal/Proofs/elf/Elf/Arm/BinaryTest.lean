module

public import Bridge.Elf.Arm.BinaryBridge

/-!
# Kernel-checked ELF64 binary bridge tests for AArch64

Constructs a minimal synthetic AArch64 `ET_EXEC` ELF64 binary (`ByteArray`) containing one scalar
function (`adrp x0, ro_tbl; add x0, x0, :lo12:ro_tbl; ret`) and one 8-byte `.rodata` table, proves
`verifyArmElf = .ok ()` in the Lean kernel (`decide +kernel`, with no extra axioms), instantiates
`verifyArmElf_layout`, and verifies kernel rejection of code mutation, `.rodata` mutation, NEON
opcode injection (`add v0.16b, v0.16b, v0.16b`), writable `.rodata`, and executable `PT_GNU_STACK`.
-/

namespace NativeRustcArm.BinaryTest

open NativeRustc.Binary.Elf64
open NativeRustcArm.BinaryBridge
open NativeRustcArm

private def u16le (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n &&& 0xFF), UInt8.ofNat ((n >>> 8) &&& 0xFF)]

private def u32le (n : Nat) : List UInt8 :=
  u16le (n &&& 0xFFFF) ++ u16le ((n >>> 16) &&& 0xFFFF)

private def u64le (n : Nat) : List UInt8 :=
  u32le (n &&& 0xFFFFFFFF) ++ u32le ((n >>> 32) &&& 0xFFFFFFFF)

/-- Build a minimal 64-bit little-endian ELF64 with 3 program headers (`PT_LOAD` code,
`PT_LOAD` rodata, `PT_GNU_STACK`) and no section headers. -/
private def mkMiniArmElf (codeWords : List UInt32) (roBytes : List UInt8)
    (roFlags : Nat := 4) (stackFlags : Nat := 6) (stackType : Nat := 0x6474e551) : ByteArray :=
  -- Layout:
  --   0x000..0x040 (64 B):  Ehdr
  --   0x040..0x0E8 (168 B): 3 Phdrs (3 * 56 B)
  --   0x0E8..0x100 (24 B):  zero padding
  --   0x100..:              code at vaddr 0x10100
  --   0x200..:              rodata at vaddr 0x20200
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
    u16le 2 ++           -- e_type = ET_EXEC
    u16le 0xB7 ++        -- e_machine = EM_AARCH64
    u32le 1 ++           -- e_version
    u64le 0x10100 ++     -- e_entry
    u64le 64 ++          -- e_phoff
    u64le 0 ++           -- e_shoff
    u32le 0 ++           -- e_flags
    u16le 64 ++          -- e_ehsize
    u16le 56 ++          -- e_phentsize
    u16le 3 ++           -- e_phnum
    u16le 64 ++          -- e_shentsize
    u16le 0 ++           -- e_shnum
    u16le 0              -- e_shstrndx
  let codeBytes := codeWords.flatMap (fun w => u32le w.toNat)
  let phdr (pType pFlags pOff pVaddr pSz : Nat) : List UInt8 :=
    u32le pType ++ u32le pFlags ++ u64le pOff ++ u64le pVaddr ++ u64le pVaddr ++
    u64le pSz ++ u64le pSz ++ u64le 0x1000
  let phCode  := phdr 1 5 0x100 0x10100 codeBytes.length
  let phRo    := phdr 1 roFlags 0x200 0x20200 roBytes.length
  let phStack := phdr stackType stackFlags 0 0 0
  let pad1 := List.replicate (0x100 - 232) (0 : UInt8)
  let pad2 := List.replicate (0x100 - codeBytes.length) (0 : UInt8)
  ⟨(ehdr ++ phCode ++ phRo ++ phStack ++ pad1 ++ codeBytes ++ pad2 ++ roBytes).toArray⟩

/-- Tiny AArch64 program:
  `0x10100: adrp x0, ro_tbl`  (page delta = 0x20000 - 0x10000 = 16 pages -> immhi=4, immlo=0 -> 0x90000080)
  `0x10104: add  x0, x0, :lo12:ro_tbl` (lo12 = 0x200 -> 0x91080000)
  `0x10108: ret` (0xD65F03C0) -/
private def miniProg : Program :=
  [ .label "mini_fn",
    .instr ⟨.W64, .ADRP (.low (.reg .X0) .W64) (.pg_hi21 (.label "ro_tbl"))⟩,
    .instr ⟨.W64, .ADD_e (.low (.reg .X0) .W64) (.low (.reg .X0) .W64) (.imm ⟨.lo12 (.label "ro_tbl"), .S0⟩)⟩,
    .instr ⟨.W64, .RET (.low (.reg .X30) .W64)⟩ ]

private def miniRoBytes : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]

private def miniSpec : ArmElfSpec where
  codeFns    := [("mini_fn", miniProg)]
  rodataSecs := [("ro_tbl", miniRoBytes)]
  hiddenSyms := ["mini_fn"]

private def miniLay : ArmElfLayout where
  codeAddrs   := [0x10100]
  rodataAddrs := [0x20200]

private def miniCodeWords : List UInt32 := [0x90000080, 0x91080000, 0xD65F03C0]

private def miniElf : ByteArray := mkMiniArmElf miniCodeWords miniRoBytes

private theorem eq_ok_unit_of_isOk {e : Except String Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.isOk, Except.toBool] at h
  | ok u => cases u; rfl

/-- Positive kernel-checked certification of `miniElf`. -/
theorem miniElf_verified : verifyArmElf miniSpec miniElf miniLay = .ok () :=
  eq_ok_unit_of_isOk (by decide +kernel)

/-- Instantiation of the layout theorem `verifyArmElf_layout` on the kernel-checked ELF bytes. -/
theorem miniElf_layout :
    let hst := verifyArmElf_structuralOk miniElf_verified
    let host := mkArmHost miniSpec miniLay hst
    (∃ k, @Placed host miniProg k) ∧
    @Labels.label (@NativeRustcArm.instLabelsOfHost host) "ro_tbl" = Int64.ofNat 0x20200 := by
  have ⟨hP, hR⟩ := verifyArmElf_layout miniSpec miniElf miniLay miniElf_verified
  exact ⟨hP 0 (by decide), hR 0 (by decide)⟩

/-- Negative kernel test: injecting AArch64 NEON word `0x4E201C00` (`add v0.16b, v0.16b, v0.16b`) is rejected. -/
theorem miniElf_rejects_neon :
    (verifyArmElf miniSpec (mkMiniArmElf [0x90000080, 0x4E201C00, 0xD65F03C0] miniRoBytes) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: mutating a `.rodata` byte is rejected. -/
theorem miniElf_rejects_rodata_flip :
    (verifyArmElf miniSpec (mkMiniArmElf miniCodeWords [1, 2, 3, 99, 5, 6, 7, 8]) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: writable `.rodata` (`PF_R | PF_W = 6`) is rejected. -/
theorem miniElf_rejects_writable_rodata :
    (verifyArmElf miniSpec (mkMiniArmElf miniCodeWords miniRoBytes (roFlags := 6)) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: executable `PT_GNU_STACK` (`PF_R | PF_W | PF_X = 7`) is rejected. -/
theorem miniElf_rejects_exec_stack :
    (verifyArmElf miniSpec (mkMiniArmElf miniCodeWords miniRoBytes (stackFlags := 7)) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: absent `PT_GNU_STACK` (`PT_NULL = 0`) is rejected. -/
theorem miniElf_rejects_missing_gnu_stack :
    (verifyArmElf miniSpec (mkMiniArmElf miniCodeWords miniRoBytes (stackType := 0)) miniLay).isOk = false := by
  decide +kernel

/-- The VM's `umull x8, w9, w8` decodes to `UMADDL` with `XZR` as the accumulator. -/
theorem decodeArm_umull :
    ((NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9ba87d28).toOption ==
      some (⟨.W64, .UMADDL (.low (.reg .X8) .W64) (.low (.reg .X9) .W32)
        (.low (.reg .X8) .W32) (.low .XZR .W64)⟩ : Instr)) = true := by
  decide +kernel

/-- The VM's `umaddl x9, w8, w9, x19` keeps the nonzero accumulator. -/
theorem decodeArm_umaddl :
    ((NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9ba94d09).toOption ==
      some (⟨.W64, .UMADDL (.low (.reg .X9) .W64) (.low (.reg .X8) .W32)
        (.low (.reg .X9) .W32) (.low (.reg .X19) .W64)⟩ : Instr)) = true := by
  decide +kernel

/-- The unallocated `sf=0` variant and the distinct `UMSUBL` opcode are not `UMADDL`. -/
theorem decodeArm_rejects_umaddl_neighbors :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x1ba94d09).isOk = false ∧
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9ba9cd09).isOk = false := by
  decide +kernel

/-- The VM's `umulh x8, x22, x26` has three 64-bit operands and no accumulator. -/
theorem decodeArm_umulh :
    ((NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9bda7ec8).toOption ==
      some (⟨.W64, .UMULH (.low (.reg .X8) .W64) (.low (.reg .X22) .W64)
        (.low (.reg .X26) .W64)⟩ : Instr)) = true := by
  decide +kernel

/-- Reject unallocated `UMULH` variants with `sf=0`, `bit15=1`, or `Ra != 31`. -/
theorem decodeArm_rejects_umulh_neighbors :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x1bda7ec8).isOk = false ∧
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9bdafec8).isOk = false ∧
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9bda7ac8).isOk = false := by
  decide +kernel

/-- Negative kernel regression: unallocated `ADD` immediate with `bit 23 = 1` (`0x9191f646`) is rejected. -/
theorem decodeArm_rejects_add_imm_bit23 :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x9191f646).isOk = false := by
  decide +kernel

/-- Negative kernel regression: ARMv8.5 MTE `ADDG` (`0x91b93899`, `bit 23 = 1`) is rejected. -/
theorem decodeArm_rejects_addg :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x91b93899).isOk = false := by
  decide +kernel

/-- Negative kernel regression: 32-bit `UBFM` with `immr = 57 >= 32` (`0x533937a5`) is rejected. -/
theorem decodeArm_rejects_ubfm32_oob :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0x533937a5).isOk = false := by
  decide +kernel

/-- Negative kernel regression: UNPREDICTABLE `LDP` writeback with `Rt2 == Rn` (`0xa9c1d6b6`) is rejected. -/
theorem decodeArm_rejects_ldp_writeback_alias :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0xa9c1d6b6).isOk = false := by
  decide +kernel

/-- Negative kernel regression: UNPREDICTABLE `LDR` pre-index with `Rt == Rn` (`0xb85f5c63`) is rejected. -/
theorem decodeArm_rejects_ldr_writeback_alias :
    (NativeRustc.Binary.Arm.decodeArmWord 0x1000 0xb85f5c63).isOk = false := by
  decide +kernel

/-- Negative kernel regression: two `PT_LOAD` segments on distinct 4 KiB pages (`0x10000` and
`0x11000`) that share the 64 KiB page `0x10000` pass the 4 KiB check and fail the AArch64 one. -/
theorem loadSegmentsDisjoint_rejects_same_64k_page :
    let phCode : Phdr :=
      { pType := PT_LOAD, pFlags := 5, pOffset := 0x100, pVaddr := 0x10100, pFilesz := 8, pMemsz := 8 }
    let phOverlap : Phdr :=
      { pType := PT_LOAD, pFlags := 6, pOffset := 0x1200, pVaddr := 0x11200, pFilesz := 8, pMemsz := 8 }
    let f : File :=
      { bytes := ByteArray.mk (Array.replicate 0x1300 0)
        ehdr := { eType := ET_EXEC, eMachine := EM_AARCH64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
        phdrs := [phCode, phOverlap], shdrs := [], symtab := [], dynsym := [], relas := [] }
    f.loadSegmentsDisjoint = true ∧ f.loadSegmentsDisjoint AARCH64_PAGE_SIZE = false := by
  decide +kernel

/-- Negative kernel regression: `Elf64.parse` rejects an AArch64 `ET_DYN` whose `DT_RELACOUNT`
covers a non-`R_AARCH64_RELATIVE` record (e.g. `R_AARCH64_NONE`, which glibc applies unconditionally
as a relative relocation on AArch64), while accepting `DT_RELACOUNT = 1` covering only the leading
`R_AARCH64_RELATIVE` record. -/
theorem parse_rejects_relacount_non_relative :
    let ehdr : List UInt8 :=
      [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
      u16le 3 ++ u16le 0xB7 ++ u32le 1 ++
      u64le 0 ++ u64le 64 ++ u64le 0 ++ u32le 0 ++
      u16le 64 ++ u16le 56 ++ u16le 2 ++ u16le 64 ++ u16le 0 ++ u16le 0
    let phdr (pType pFlags pOff pVaddr pSz : Nat) : List UInt8 :=
      u32le pType ++ u32le pFlags ++ u64le pOff ++ u64le pVaddr ++ u64le pVaddr ++
      u64le pSz ++ u64le pSz ++ u64le 0x1000
    let phLoad := phdr 1 6 0x100 0x20100 0x100
    let phDyn  := phdr 2 6 0x100 0x20100 80
    let pad1   := List.replicate (0x100 - 64 - 112) (0 : UInt8)
    let rela0  : List UInt8 := u64le 0x20190 ++ u64le 1027 ++ u64le 0x1000
    let rela1  : List UInt8 := u64le 0x20190 ++ u64le 0 ++ u64le 0x6666
    let tail   := List.replicate (0x100 - 80 - 48) (0 : UInt8)
    let mkElf (relacount : Nat) : ByteArray :=
      let dynEntries : List UInt8 :=
        u64le 7 ++ u64le 0x20150 ++
        u64le 8 ++ u64le 48 ++
        u64le 9 ++ u64le 24 ++
        u64le 0x6ffffff9 ++ u64le relacount ++
        u64le 0 ++ u64le 0
      ⟨(ehdr ++ phLoad ++ phDyn ++ pad1 ++ dynEntries ++ rela0 ++ rela1 ++ tail).toArray⟩
    (parse (mkElf 2)).isOk = false ∧ (parse (mkElf 1)).isOk = true := by
  decide +kernel

end NativeRustcArm.BinaryTest
