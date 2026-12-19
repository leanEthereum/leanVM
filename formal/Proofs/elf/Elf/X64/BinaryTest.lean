module

public import Bridge.Elf.X64.BinaryBridge
import Kraken.X64.Parser

/-!
# Kernel-checked ELF64 binary bridge tests for x86-64

Constructs a minimal synthetic x86-64 `ET_EXEC` ELF64 binary (`ByteArray`) containing one scalar
function (`leaq ro_tbl(%rip), %rax; retq`) and one 8-byte `.rodata` table, proves
`verifyX64Elf = .ok ()` in the Lean kernel (`decide +kernel`, with no extra axioms), instantiates
`verifyX64Elf_layout`, and verifies kernel rejection of code mutation, `.rodata` mutation, VEX/AVX
opcode injection, writable `.rodata`, and executable `PT_GNU_STACK`.
-/

namespace NativeRustcX64.BinaryTest

open NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge
open NativeRustcX64

private def u16le (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n &&& 0xFF), UInt8.ofNat ((n >>> 8) &&& 0xFF)]

private def u32le (n : Nat) : List UInt8 :=
  u16le (n &&& 0xFFFF) ++ u16le ((n >>> 16) &&& 0xFFFF)

private def u64le (n : Nat) : List UInt8 :=
  u32le (n &&& 0xFFFFFFFF) ++ u32le ((n >>> 32) &&& 0xFFFFFFFF)

private def mkMiniX64Elf (codeBytes roBytes : List UInt8)
    (roFlags : Nat := 4) (stackFlags : Nat := 6) (stackType : Nat := 0x6474e551) : ByteArray :=
  let ehdr : List UInt8 :=
    [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
    u16le 2 ++           -- e_type = ET_EXEC
    u16le 0x3E ++        -- e_machine = EM_X86_64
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
  let phdr (pType pFlags pOff pVaddr pSz : Nat) : List UInt8 :=
    u32le pType ++ u32le pFlags ++ u64le pOff ++ u64le pVaddr ++ u64le pVaddr ++
    u64le pSz ++ u64le pSz ++ u64le 0x1000
  let phCode  := phdr 1 5 0x100 0x10100 codeBytes.length
  let phRo    := phdr 1 roFlags 0x200 0x20200 roBytes.length
  let phStack := phdr stackType stackFlags 0 0 0
  let pad1 := List.replicate (0x100 - 232) (0 : UInt8)
  let pad2 := List.replicate (0x100 - codeBytes.length) (0 : UInt8)
  ⟨(ehdr ++ phCode ++ phRo ++ phStack ++ pad1 ++ codeBytes ++ pad2 ++ roBytes).toArray⟩

/-- Tiny x86-64 program:
  `0x10100: 48 8d 05 f9 00 01 00` = `leaq 0x100f9(%rip), %rax` (`nextPc = 0x10107`, `0x10107 + 0x100f9 = 0x20200`)
  `0x10107: c3`                   = `retq` -/
private def miniProg : Program :=
  [ .label "mini_fn",
    .instr (.regular .W64 .W64 (.lea .rax
      { base := some .rip, idx := none, disp := .sub (.label "ro_tbl") .after_current_instruction })),
    .instr (.regular .W64 .W64 .ret) ]

private def miniRoBytes : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]

private def miniSpec : X64ElfSpec where
  codeFns    := [("mini_fn", miniProg)]
  rodataSecs := [("ro_tbl", miniRoBytes)]
  gotSyms    := []
  hiddenSyms := ["mini_fn"]

private def miniLay : X64ElfLayout where
  codeAddrs   := [0x10100]
  instrSizes  := [[7, 1]]
  rodataAddrs := [0x20200]
  gotAddrs    := []

private def miniCodeBytes : List UInt8 := [0x48, 0x8d, 0x05, 0xf9, 0x00, 0x01, 0x00, 0xc3]

private def miniElf : ByteArray := mkMiniX64Elf miniCodeBytes miniRoBytes

private theorem eq_ok_unit_of_isOk {e : Except String Unit} (h : e.isOk = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.isOk, Except.toBool] at h
  | ok u => cases u; rfl

/-- Positive kernel-checked certification of `miniElf`. -/
theorem miniElf_verified : verifyX64Elf miniSpec miniElf miniLay = .ok () :=
  eq_ok_unit_of_isOk (by decide +kernel)

/-- Instantiation of the layout theorem `verifyX64Elf_layout` on the kernel-checked ELF bytes. -/
theorem miniElf_layout :
    let hst := verifyX64Elf_structuralOk miniElf_verified
    let host := mkX64Host miniSpec miniLay hst
    (∃ k, @Placed host miniProg k) ∧
    @Labels.label (@instLabelsOfHost host) "ro_tbl" = Int64.ofNat 0x20200 := by
  have ⟨hP, hR, _⟩ := verifyX64Elf_layout miniSpec miniElf miniLay miniElf_verified
  exact ⟨hP 0 (by decide), hR 0 (by decide)⟩

private def retSpec : X64ElfSpec :=
  { miniSpec with codeFns := [("mini_fn", [.label "mini_fn", .instr (.regular .W64 .W64 .ret)])] }

private def retLay (addr : Nat) : X64ElfLayout :=
  { miniLay with codeAddrs := [addr], instrSizes := [[1]] }

/-- The function `retq` at an aligned entry is accepted, and at an entry that is not
`functionAlign`-aligned rejected, the bytes being the same. -/
theorem retElf_entry_alignment :
    (verifyX64Elf retSpec (mkMiniX64Elf [0xc3] miniRoBytes) (retLay 0x10100)).isOk = true ∧
    (verifyX64Elf retSpec (mkMiniX64Elf [0x90, 0xc3] miniRoBytes) (retLay 0x10101)).isOk = false := by
  decide +kernel

/-- Negative kernel test: flipping 1 displacement byte in `leaq` is rejected. -/
theorem miniElf_rejects_code_flip :
    (verifyX64Elf miniSpec
      (mkMiniX64Elf [0x48, 0x8d, 0x05, 0xfa, 0x00, 0x01, 0x00, 0xc3] miniRoBytes) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: VEX prefix (`0xC5`) injection is rejected. -/
theorem miniElf_rejects_vex :
    (verifyX64Elf miniSpec
      (mkMiniX64Elf [0xc5, 0xf8, 0x77, 0x90, 0x90, 0x90, 0x90, 0xc3] miniRoBytes) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: mutating a `.rodata` byte is rejected. -/
theorem miniElf_rejects_rodata_flip :
    (verifyX64Elf miniSpec (mkMiniX64Elf miniCodeBytes [1, 2, 3, 99, 5, 6, 7, 8]) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: writable `.rodata` (`PF_R | PF_W = 6`) is rejected. -/
theorem miniElf_rejects_writable_rodata :
    (verifyX64Elf miniSpec (mkMiniX64Elf miniCodeBytes miniRoBytes (roFlags := 6)) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: executable `PT_GNU_STACK` (`PF_R | PF_W | PF_X = 7`) is rejected. -/
theorem miniElf_rejects_exec_stack :
    (verifyX64Elf miniSpec (mkMiniX64Elf miniCodeBytes miniRoBytes (stackFlags := 7)) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel test: absent `PT_GNU_STACK` (`PT_NULL = 0`) is rejected. -/
theorem miniElf_rejects_missing_gnu_stack :
    (verifyX64Elf miniSpec (mkMiniX64Elf miniCodeBytes miniRoBytes (stackType := 0)) miniLay).isOk = false := by
  decide +kernel

/-- Negative kernel regression: undocumented `0xF6 /1` (`TEST r/m8, imm8` alias) is rejected. -/
theorem decodeX64_rejects_f6_slash1 :
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0xF6, 0xC8, 0x01]) 0 0x1000).isOk = false := by
  decide +kernel

/-- The decoder's instruction and length for the bytes at `0x1000`. -/
private def decodesTo (bs : List UInt8) (i : Instr) (n : Nat) : Bool :=
  match NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk bs.toArray) 0 0x1000 with
  | .ok (d, m) => d == i && m == n
  | .error _ => false

/-- The `0x66` form `mov m16, r16` decodes to the instruction Kraken parses from its text. -/
theorem decodeX64_mov16_store :
    decodesTo [0x66, 0x89, 0x44, 0x24, 0x32] ⸨instr| movw %ax, 0x32(%rsp) ⸩ 5 = true := by
  decide +kernel

/-- `mov m16, r16` with a REX prefix and an extended register. -/
theorem decodeX64_mov16_store_rex :
    decodesTo [0x66, 0x44, 0x89, 0x7c, 0x24, 0x20] ⸨instr| movw %r15w, 0x20(%rsp) ⸩ 6 = true := by
  decide +kernel

/-- `mov m16, r16` with a base and a SIB index. -/
theorem decodeX64_mov16_store_index :
    decodesTo [0x66, 0x89, 0x4c, 0x04, 0x08] ⸨instr| movw %cx, 0x8(%rsp,%rax) ⸩ 5 = true := by
  decide +kernel

/-- `mov m16, imm16`. -/
theorem decodeX64_mov16_store_imm :
    decodesTo [0x66, 0xc7, 0x84, 0x24, 0x26, 0x0d, 0x00, 0x00, 0x34, 0x32]
      ⸨instr| movw $12852, 3366(%rsp) ⸩ 10 = true := by
  decide +kernel

/-- `mov m16, imm16` with an immediate of `0x8000` or more, read signed as LLVM prints it. -/
theorem decodeX64_mov16_store_imm_negative :
    decodesTo [0x66, 0xc7, 0x44, 0x24, 0x08, 0xff, 0xff] ⸨instr| movw $-1, 8(%rsp) ⸩ 7 = true ∧
    decodesTo [0x66, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x80] ⸨instr| movw $-32768, 8(%rsp) ⸩ 7 = true := by
  decide +kernel

/-- The 16-bit compares read and compare the degree and indices of packed terms. -/
theorem decodeX64_cmp16 :
    decodesTo [0x66, 0x41, 0x83, 0xF9, 0x03] ⸨instr| cmpw $3, %r9w ⸩ 5 = true ∧
    decodesTo [0x66, 0x45, 0x39, 0x0A] ⸨instr| cmpw %r9w, (%r10) ⸩ 4 = true ∧
    decodesTo [0x66, 0x43, 0x3B, 0x2C, 0x63] ⸨instr| cmpw (%r11,%r12,2), %bp ⸩ 5 = true := by
  decide +kernel

/-- `push imm8` and `push imm32` decode, with their immediate sign-extended, to the instructions
Kraken parses from their text. -/
theorem decodeX64_push_imm :
    decodesTo [0x6A, 0x80] ⸨instr| pushq $-128 ⸩ 2 = true ∧
    decodesTo [0x68, 0, 0, 0, 0x80] ⸨instr| pushq $-2147483648 ⸩ 5 = true := by
  decide +kernel

/-- `rep movsq`, `rep movsl` and `rep movsb` decode to the instructions Kraken parses from their
text; every other `0xF3` form stays rejected. -/
theorem decodeX64_rep_movs :
    decodesTo [0xf3, 0x48, 0xa5] ⸨instr| rep movsq ⸩ 3 = true ∧
    decodesTo [0xf3, 0xa5] ⸨instr| rep movsl ⸩ 2 = true ∧
    decodesTo [0xf3, 0xa4] ⸨instr| rep movsb ⸩ 2 = true ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0xF3, 0x48, 0xAB]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0xF3, 0x0F, 0xB8, 0xC0]) 0 0x1000).isOk = false := by
  decide +kernel

/-- Negative kernel regression: every other `0x66`-prefixed form stays rejected: with `REX.W`, the
load `mov r16, r/m16`, a repeated prefix, `add r/m16, r16`, and a register destination for MOV.
Group `0x83` accepts only the 16-bit compare. -/
theorem decodeX64_rejects_other_0x66 :
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0x48, 0x89, 0x44, 0x24, 0x32]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0x8B, 0x44, 0x24, 0x32]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0x66, 0x89, 0x44, 0x24, 0x32]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0x01, 0xC0]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0x89, 0xC8]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0xC7, 0x44, 0x24, 0x08, 0x34, 0x12]) 0 0x1000).isOk = true ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0xC7, 0xC0, 0x34, 0x12]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0x66, 0x41, 0x83, 0xC1, 0x03]) 0 0x1000).isOk = false := by
  decide +kernel

/-- Negative kernel regression (Attack B): two `PT_LOAD` segments sharing a 4 KiB virtual page
(non-overlapping byte ranges `[0x10100, 0x10108)` and `[0x10200, 0x10208)` on page `0x10000`) are
rejected by `loadSegmentsDisjoint`. -/
theorem loadSegmentsDisjoint_rejects_same_page :
    let phCode : Phdr :=
      { pType := PT_LOAD, pFlags := 5, pOffset := 0x100, pVaddr := 0x10100, pFilesz := 8, pMemsz := 8 }
    let phOverlap : Phdr :=
      { pType := PT_LOAD, pFlags := 6, pOffset := 0x200, pVaddr := 0x10200, pFilesz := 8, pMemsz := 8 }
    let f : File :=
      { bytes := ByteArray.mk (Array.replicate 0x300 0)
        ehdr := { eType := ET_EXEC, eMachine := EM_X86_64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
        phdrs := [phCode, phOverlap], shdrs := [], symtab := [], dynsym := [], relas := [] }
    f.loadSegmentsDisjoint = false := by
  decide +kernel

/-- Negative kernel regression (Attack C): duplicate `PT_GNU_RELRO` headers are rejected by `inRelro`. -/
theorem inRelro_rejects_duplicate_relro :
    let r1 : Phdr :=
      { pType := PT_GNU_RELRO, pFlags := 4, pOffset := 0, pVaddr := 0x30000, pFilesz := 0x1000, pMemsz := 0x1000 }
    let r2 : Phdr :=
      { pType := PT_GNU_RELRO, pFlags := 4, pOffset := 0, pVaddr := 0x40000, pFilesz := 0x1000, pMemsz := 0x1000 }
    let f : File :=
      { bytes := ByteArray.empty
        ehdr := { eType := ET_DYN, eMachine := EM_X86_64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
        phdrs := [r1, r2], shdrs := [], symtab := [], dynsym := [], relas := [] }
    f.inRelro 0x30100 8 = false := by
  decide +kernel

/-- Negative kernel regression (Attack C2): a GOT slot on a partial tail page of `PT_GNU_RELRO`
(`p_vaddr + p_memsz = 0x30800`, rounded down by `glibc`/`musl` to `0x30000`) is rejected by `inRelro`. -/
theorem inRelro_rejects_partial_tail_page :
    let r : Phdr :=
      { pType := PT_GNU_RELRO, pFlags := 4, pOffset := 0, pVaddr := 0x30000, pFilesz := 0x800, pMemsz := 0x800 }
    let f : File :=
      { bytes := ByteArray.empty
        ehdr := { eType := ET_DYN, eMachine := EM_X86_64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 1, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
        phdrs := [r], shdrs := [], symtab := [], dynsym := [], relas := [] }
    f.inRelro 0x30100 8 = false := by
  decide +kernel

/-- Negative kernel regression (Attack A): `PT_DYNAMIC` whose `p_offset` disagrees with the
`PT_LOAD` mapping of `p_vaddr` is rejected by `parseDynamic`. -/
theorem parseDynamic_rejects_vaddr_offset_desync :
    let ehdr : Ehdr :=
      { eType := ET_DYN, eMachine := EM_X86_64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
    let phLoad : Phdr :=
      { pType := PT_LOAD, pFlags := 6, pOffset := 0x100, pVaddr := 0x20100, pFilesz := 0x100, pMemsz := 0x100 }
    let phDyn : Phdr :=
      { pType := PT_DYNAMIC, pFlags := 6, pOffset := 0x200, pVaddr := 0x20100, pFilesz := 16, pMemsz := 16 }
    (parseDynamic (ByteArray.mk (Array.replicate 0x300 0)) ehdr [phLoad, phDyn] []).isOk = false := by
  decide +kernel

/-- Negative kernel regression: `parseDynamic` rejects a `.dynsym` entry whose `st_name` is
outside `DT_STRSZ` or lacks a NUL terminator strictly within `[DT_STRTAB, DT_STRTAB + DT_STRSZ)`,
while accepting the same file when `DT_STRSZ` covers the terminating NUL byte. -/
theorem parseDynamic_rejects_unterminated_or_oob_dynsym_name :
    let ehdr : Ehdr :=
      { eType := ET_DYN, eMachine := EM_X86_64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
    let phLoad : Phdr :=
      { pType := PT_LOAD, pFlags := 6, pOffset := 0x100, pVaddr := 0x20100, pFilesz := 0x100, pMemsz := 0x100 }
    let phDyn : Phdr :=
      { pType := PT_DYNAMIC, pFlags := 6, pOffset := 0x100, pVaddr := 0x20100, pFilesz := 80, pMemsz := 80 }
    let pad := List.replicate 0x100 (0 : UInt8)
    -- Layout inside PT_LOAD [0x20100, 0x20200):
    --   +0x00..+0x50 (80 B): PT_DYNAMIC (DT_HASH, DT_STRTAB, DT_SYMTAB, DT_STRSZ, DT_NULL)
    --   +0x50..+0x64 (20 B): DT_HASH (nbucket=1, nchain=2, bucket=[0], chain=[0, 0])
    --   +0x64..+0x69 (5 B):  DT_STRTAB ("\0abc\0")
    --   +0x69..+0x70 (7 B):  zero padding
    --   +0x70..+0xA0 (48 B): DT_SYMTAB (sym 0: st_name=0; sym 1: st_name=1)
    let hashBytes : List UInt8 := u32le 1 ++ u32le 2 ++ u32le 0 ++ u32le 0 ++ u32le 0
    let strBytes  : List UInt8 := [0x00, 0x61, 0x62, 0x63, 0x00]
    let sym0      : List UInt8 := List.replicate 24 0
    let sym1      : List UInt8 := u32le 1 ++ List.replicate 20 0
    let mkDyn (strSz : Nat) : ByteArray :=
      let dyn : List UInt8 :=
        u64le 4 ++ u64le 0x20150 ++
        u64le 5 ++ u64le 0x20164 ++
        u64le 6 ++ u64le 0x20170 ++
        u64le 10 ++ u64le strSz ++
        u64le 0 ++ u64le 0
      let tail := List.replicate (0x100 - 0xA0) (0 : UInt8)
      ⟨(pad ++ dyn ++ hashBytes ++ strBytes ++ List.replicate 7 0 ++ sym0 ++ sym1 ++ tail).toArray⟩
    (parseDynamic (mkDyn 3) ehdr [phLoad, phDyn] []).isOk = false ∧
    (parseDynamic (mkDyn 1) ehdr [phLoad, phDyn] []).isOk = false ∧
    (parseDynamic (mkDyn 5) ehdr [phLoad, phDyn] []).isOk = true := by
  decide +kernel

/-- Negative kernel regression: `parseSysvHashCount` rejects a SysV `DT_HASH` table whose bucket or
chain entries reference a symbol index `>= nchain`, or whose full table extends past `PT_LOAD`
`p_filesz`, while accepting a bounded table with indices strictly below `nchain`. -/
theorem parseSysvHashCount_rejects_oob_indices :
    let phLoad : Phdr :=
      { pType := PT_LOAD, pFlags := 4, pOffset := 0, pVaddr := 0x1000, pFilesz := 32, pMemsz := 32 }
    let shortPhLoad : Phdr :=
      { pType := PT_LOAD, pFlags := 4, pOffset := 0, pVaddr := 0x1000, pFilesz := 16, pMemsz := 16 }
    let pad := List.replicate 12 (0 : UInt8)
    let badBucket : ByteArray := ⟨(u32le 1 ++ u32le 2 ++ u32le 2 ++ u32le 0 ++ u32le 0 ++ pad).toArray⟩
    let badChain  : ByteArray := ⟨(u32le 1 ++ u32le 2 ++ u32le 1 ++ u32le 0 ++ u32le 2 ++ pad).toArray⟩
    let goodHash  : ByteArray := ⟨(u32le 1 ++ u32le 2 ++ u32le 1 ++ u32le 0 ++ u32le 0 ++ pad).toArray⟩
    (parseSysvHashCount badBucket [phLoad] 0x1000).isOk = false ∧
    (parseSysvHashCount badChain [phLoad] 0x1000).isOk = false ∧
    (parseSysvHashCount goodHash [shortPhLoad] 0x1000).isOk = false ∧
    (parseSysvHashCount goodHash [phLoad] 0x1000).isOk = true := by
  decide +kernel

/-- Negative kernel regression: `parseDynamic` rejects `DT_RELACOUNT * 24 > DT_RELASZ`, while
accepting `DT_RELACOUNT = 0` with `DT_RELASZ = 0`. -/
theorem parseDynamic_rejects_relacount_exceeding_relasz :
    let ehdr : Ehdr :=
      { eType := ET_DYN, eMachine := EM_X86_64, eEntry := 0, ePhoff := 0, eShoff := 0, ePhentsize := 56, ePhnum := 2, eShentsize := 64, eShnum := 0, eShstrndx := 0 }
    let phLoad : Phdr :=
      { pType := PT_LOAD, pFlags := 6, pOffset := 0x100, pVaddr := 0x20100, pFilesz := 0x100, pMemsz := 0x100 }
    let phDyn : Phdr :=
      { pType := PT_DYNAMIC, pFlags := 6, pOffset := 0x100, pVaddr := 0x20100, pFilesz := 32, pMemsz := 32 }
    let pad := List.replicate 0x100 (0 : UInt8)
    let tail := List.replicate (0x100 - 32) (0 : UInt8)
    let badDyn : ByteArray := ⟨(pad ++ u64le 0x6ffffff9 ++ u64le 1 ++ u64le 0 ++ u64le 0 ++ tail).toArray⟩
    let goodDyn : ByteArray := ⟨(pad ++ u64le 0x6ffffff9 ++ u64le 0 ++ u64le 0 ++ u64le 0 ++ tail).toArray⟩
    (parseDynamic badDyn ehdr [phLoad, phDyn] []).isOk = false ∧
    (parseDynamic goodDyn ehdr [phLoad, phDyn] []).isOk = true := by
  decide +kernel

/-- Negative kernel regression: `Elf64.parse` rejects a dynamic relocation whose nonzero `symIdx`
is outside `dynsym`, while accepting the same relocation with `symIdx = 0`. -/
theorem parse_rejects_oob_rela_symIdx :
    let ehdr : List UInt8 :=
      [0x7F, 0x45, 0x4C, 0x46, 2, 1, 1, 0] ++ List.replicate 8 0 ++
      u16le 3 ++ u16le 0x3E ++ u32le 1 ++
      u64le 0 ++ u64le 64 ++ u64le 0 ++ u32le 0 ++
      u16le 64 ++ u16le 56 ++ u16le 2 ++ u16le 64 ++ u16le 0 ++ u16le 0
    let phdr (pType pFlags pOff pVaddr pSz : Nat) : List UInt8 :=
      u32le pType ++ u32le pFlags ++ u64le pOff ++ u64le pVaddr ++ u64le pVaddr ++
      u64le pSz ++ u64le pSz ++ u64le 0x1000
    let phLoad := phdr 1 6 0x100 0x20100 0x100
    let phDyn  := phdr 2 6 0x100 0x20100 64
    let pad1   := List.replicate (0x100 - 64 - 112) (0 : UInt8)
    let dynEntries : List UInt8 :=
      u64le 7 ++ u64le 0x20140 ++
      u64le 8 ++ u64le 24 ++
      u64le 9 ++ u64le 24 ++
      u64le 0 ++ u64le 0
    let mkRela (symIdx : Nat) : List UInt8 :=
      u64le 0x20180 ++ u64le ((symIdx <<< 32) ||| 6) ++ u64le 0
    let tail := List.replicate (0x100 - 64 - 24) (0 : UInt8)
    let mkElf (symIdx : Nat) : ByteArray :=
      ⟨(ehdr ++ phLoad ++ phDyn ++ pad1 ++ dynEntries ++ mkRela symIdx ++ tail).toArray⟩
    (parse (mkElf 1)).isOk = false ∧ (parse (mkElf 0)).isOk = true := by
  decide +kernel

end NativeRustcX64.BinaryTest
