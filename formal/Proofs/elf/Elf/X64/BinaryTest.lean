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
    @Kraken.Labels.label! (@instLabelsOfHost host) "ro_tbl" = Int64.ofNat 0x20200 := by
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

/-- Negative kernel test: an injected VEX instruction (`vzeroupper`, `0xC5 0xF8 0x77`) is rejected: it
decodes, and the program has another instruction there. -/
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
text; `rep stosq` and `endbr64` are rejected. -/
theorem decodeX64_rep_movs :
    decodesTo [0xf3, 0x48, 0xa5] ⸨instr| rep movsq ⸩ 3 = true ∧
    decodesTo [0xf3, 0xa5] ⸨instr| rep movsl ⸩ 2 = true ∧
    decodesTo [0xf3, 0xa4] ⸨instr| rep movsb ⸩ 2 = true ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0xF3, 0x48, 0xAB]) 0 0x1000).isOk = false ∧
    (NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk #[0xF3, 0x0F, 0x1E, 0xFA]) 0 0x1000).isOk = false := by
  decide +kernel

/-- Whether each list of bytes decodes to its instruction, with no byte left. -/
private def decodeAll (l : List (List UInt8 × Instr)) : Bool :=
  l.all fun (bs, i) => decodesTo bs i bs.length

/-- Whether the decoder rejects each list of bytes. -/
private def rejectsAll (l : List (List UInt8)) : Bool :=
  l.all fun bs => !(NativeRustc.Binary.X64.decodeX64Instr (ByteArray.mk bs.toArray) 0 0x1000).isOk

/-- The forms with `lock`, `xchg` with memory, `div`, `ud2`, `pause`, `sfence`, the bit counts, `bt` and
`movslq` decode to the instructions that Kraken parses from their text. LLVM's assembler gave the
bytes. -/
theorem decodeX64_scalar_forms :
    decodeAll [
      ([0xf0, 0x48, 0x0f, 0xb1, 0x0b], ⸨instr| lock cmpxchgq %rcx, (%rbx) ⸩),
      ([0xf0, 0x41, 0x0f, 0xb1, 0x49, 0x08], ⸨instr| lock cmpxchgl %ecx, 8(%r9) ⸩),
      ([0xf0, 0x4d, 0x0f, 0xc1, 0x0c, 0xc0], ⸨instr| lock xaddq %r9, (%r8,%rax,8) ⸩),
      ([0xf0, 0x48, 0xff, 0x07], ⸨instr| lock incq (%rdi) ⸩),
      ([0xf0, 0x48, 0xff, 0x08], ⸨instr| lock decq (%rax) ⸩),
      ([0x86, 0x07], ⸨instr| xchgb %al, (%rdi) ⸩),
      ([0x48, 0x87, 0x4c, 0x24, 0x10], ⸨instr| xchgq %rcx, 16(%rsp) ⸩),
      ([0x48, 0xf7, 0xf6], ⸨instr| divq %rsi ⸩),
      ([0xf7, 0x74, 0x24, 0x08], ⸨instr| divl 8(%rsp) ⸩),
      ([0xf6, 0xf1], ⸨instr| divb %cl ⸩),
      ([0x0f, 0x0b], ⸨instr| ud2 ⸩),
      ([0xf3, 0x90], ⸨instr| pause ⸩),
      ([0x0f, 0xae, 0xf8], ⸨instr| sfence ⸩),
      ([0xf3, 0x48, 0x0f, 0xbc, 0xd5], ⸨instr| tzcntq %rbp, %rdx ⸩),
      ([0xf3, 0x0f, 0xbc, 0x07], ⸨instr| tzcntl (%rdi), %eax ⸩),
      ([0xf3, 0x4c, 0x0f, 0xbd, 0xc8], ⸨instr| lzcntq %rax, %r9 ⸩),
      ([0xf3, 0x48, 0x0f, 0xb8, 0xc5], ⸨instr| popcntq %rbp, %rax ⸩),
      ([0x4c, 0x0f, 0xbd, 0xd2], ⸨instr| bsrq %rdx, %r10 ⸩),
      ([0x0f, 0xbd, 0xc1], ⸨instr| bsrl %ecx, %eax ⸩),
      ([0x48, 0x0f, 0xba, 0xe7, 0x21], ⸨instr| btq $33, %rdi ⸩),
      ([0x0f, 0xba, 0xe0, 0x07], ⸨instr| btl $7, %eax ⸩),
      ([0x48, 0x63, 0xd1], ⸨instr| movslq %ecx, %rdx ⸩),
      ([0x4c, 0x63, 0x04, 0x87], ⸨instr| movslq (%rdi,%rax,4), %r8 ⸩)] = true := by
  decide +kernel

/-- The 16-bit forms decode to the instructions that Kraken parses from
their text. LLVM's assembler gave the bytes. -/
theorem decodeX64_word_forms :
    decodeAll [
      ([0x66, 0xf3, 0x45, 0x0f, 0xbd, 0xc0], ⸨instr| lzcntw %r8w, %r8w ⸩),
      ([0x66, 0xf3, 0x0f, 0xbc, 0xc8], ⸨instr| tzcntw %ax, %cx ⸩),
      ([0x66, 0xf3, 0x0f, 0xb8, 0xc2], ⸨instr| popcntw %dx, %ax ⸩),
      ([0x66, 0x81, 0xf9, 0x2c, 0x01], ⸨instr| cmpw $300, %cx ⸩),
      ([0x66, 0x81, 0x3f, 0xd4, 0xfe], ⸨instr| cmpw $-300, (%rdi) ⸩),
      ([0x66, 0x83, 0xf0, 0x07], ⸨instr| xorw $7, %ax ⸩),
      ([0x66, 0x85, 0xc8], ⸨instr| testw %cx, %ax ⸩),
      ([0x66, 0x21, 0x0f], ⸨instr| andw %cx, (%rdi) ⸩),
      ([0x66, 0x44, 0x03, 0x0f], ⸨instr| addw (%rdi), %r9w ⸩),
      ([0x66, 0xff, 0xc0], ⸨instr| incw %ax ⸩),
      ([0x66, 0x41, 0xff, 0xce], ⸨instr| decw %r14w ⸩),
      ([0x66, 0xf7, 0xf1], ⸨instr| divw %cx ⸩),
      ([0x66, 0xb9, 0x34, 0x12], ⸨instr| movw $4660, %cx ⸩),
      ([0x66, 0x41, 0xb9, 0xfe, 0xff], ⸨instr| movw $-2, %r9w ⸩)] = true := by
  decide +kernel

/-- The VEX-encoded BMI1 and BMI2 forms decode to the instructions that Kraken parses from
their text. LLVM's assembler gave the bytes. -/
theorem decodeX64_bmi_forms :
    decodeAll [
      ([0xc4, 0xe2, 0xf0, 0xf2, 0x07], ⸨instr| andnq (%rdi), %rcx, %rax ⸩),
      ([0xc4, 0x42, 0x28, 0xf2, 0xd9], ⸨instr| andnl %r9d, %r10d, %r11d ⸩),
      ([0xc4, 0xe2, 0xf8, 0xf3, 0xc9], ⸨instr| blsrq %rcx, %rax ⸩),
      ([0xc4, 0xe2, 0xf0, 0xf5, 0x47, 0x08], ⸨instr| bzhiq %rcx, 8(%rdi), %rax ⸩),
      ([0xc4, 0x62, 0x30, 0xf5, 0xd0], ⸨instr| bzhil %r9d, %eax, %r10d ⸩),
      ([0xc4, 0xe2, 0xf1, 0xf7, 0xc2], ⸨instr| shlxq %rcx, %rdx, %rax ⸩),
      ([0xc4, 0x62, 0xb3, 0xf7, 0x14, 0x24], ⸨instr| shrxq %r9, (%rsp), %r10 ⸩),
      ([0xc4, 0xe2, 0x73, 0xf7, 0xc2], ⸨instr| shrxl %ecx, %edx, %eax ⸩),
      ([0xc4, 0xe2, 0xf3, 0xf6, 0x07], ⸨instr| mulxq (%rdi), %rcx, %rax ⸩),
      ([0xc4, 0x42, 0xab, 0xf6, 0xd9], ⸨instr| mulxq %r9, %r10, %r11 ⸩),
      ([0xc4, 0xe2, 0xeb, 0xf5, 0xc1], ⸨instr| pdepq %rcx, %rdx, %rax ⸩),
      ([0xc4, 0xe3, 0xfb, 0xf0, 0xc2, 0x29], ⸨instr| rorxq $41, %rdx, %rax ⸩),
      ([0xc4, 0x63, 0x7b, 0xf0, 0x0f, 0x07], ⸨instr| rorxl $7, (%rdi), %r9d ⸩)] = true := by
  decide +kernel

/-- The VEX-encoded moves decode to the instructions that Kraken parses from
their text. LLVM's assembler gave the bytes. -/
theorem decodeX64_move_forms :
    decodeAll [
      ([0xc5, 0xfc, 0x10, 0x0f], ⸨instr| vmovups (%rdi), %ymm1 ⸩),
      ([0xc5, 0x78, 0x11, 0x4c, 0x24, 0x10], ⸨instr| vmovups %xmm9, 16(%rsp) ⸩),
      ([0xc5, 0xfc, 0x28, 0x5c, 0x24, 0x20], ⸨instr| vmovaps 32(%rsp), %ymm3 ⸩),
      ([0xc5, 0xfc, 0x29, 0x1c, 0xc8], ⸨instr| vmovaps %ymm3, (%rax,%rcx,8) ⸩),
      ([0xc5, 0xfd, 0x10, 0x0f], ⸨instr| vmovupd (%rdi), %ymm1 ⸩),
      ([0xc5, 0xfd, 0x11, 0x0f], ⸨instr| vmovupd %ymm1, (%rdi) ⸩),
      ([0xc5, 0x79, 0x28, 0x07], ⸨instr| vmovapd (%rdi), %xmm8 ⸩),
      ([0xc4, 0x41, 0x79, 0x29, 0x01], ⸨instr| vmovapd %xmm8, (%r9) ⸩),
      ([0xc5, 0xfd, 0x6f, 0x17], ⸨instr| vmovdqa (%rdi), %ymm2 ⸩),
      ([0xc5, 0x7d, 0x7f, 0x26], ⸨instr| vmovdqa %ymm12, (%rsi) ⸩),
      ([0xc5, 0xfa, 0x6f, 0x57, 0x01], ⸨instr| vmovdqu 1(%rdi), %xmm2 ⸩),
      ([0xc5, 0xfe, 0x7f, 0x56, 0x01], ⸨instr| vmovdqu %ymm2, 1(%rsi) ⸩),
      ([0xc5, 0xfd, 0xe7, 0x07], ⸨instr| vmovntdq %ymm0, (%rdi) ⸩),
      ([0xc5, 0xf8, 0x13, 0x0f], ⸨instr| vmovlps %xmm1, (%rdi) ⸩),
      ([0xc5, 0xf0, 0x16, 0xc2], ⸨instr| vmovlhps %xmm2, %xmm1, %xmm0 ⸩),
      ([0xc5, 0xfb, 0x12, 0xe3], ⸨instr| vmovddup %xmm3, %xmm4 ⸩),
      ([0xc5, 0xf9, 0x6e, 0xc8], ⸨instr| vmovd %eax, %xmm1 ⸩),
      ([0xc5, 0xf9, 0x7e, 0x0f], ⸨instr| vmovd %xmm1, (%rdi) ⸩),
      ([0xc4, 0x61, 0xf9, 0x6e, 0xc8], ⸨instr| vmovq %rax, %xmm9 ⸩),
      ([0xc4, 0x61, 0xf9, 0x7e, 0xc8], ⸨instr| vmovq %xmm9, %rax ⸩),
      ([0xc5, 0xfa, 0x7e, 0xd1], ⸨instr| vmovq %xmm1, %xmm2 ⸩),
      ([0xc5, 0xfa, 0x10, 0x0f], ⸨instr| vmovss (%rdi), %xmm1 ⸩),
      ([0xc5, 0xfb, 0x10, 0x0f], ⸨instr| vmovsd (%rdi), %xmm1 ⸩),
      ([0xc5, 0xfb, 0x11, 0x0f], ⸨instr| vmovsd %xmm1, (%rdi) ⸩),
      ([0xc5, 0xfc, 0x50, 0xc1], ⸨instr| vmovmskps %ymm1, %eax ⸩),
      ([0xc5, 0xf9, 0x50, 0xc9], ⸨instr| vmovmskpd %xmm1, %ecx ⸩),
      ([0xc4, 0xc1, 0x7d, 0xd7, 0xc1], ⸨instr| vpmovmskb %ymm9, %eax ⸩),
      ([0xc4, 0xe2, 0xf5, 0x8c, 0x17], ⸨instr| vpmaskmovq (%rdi), %ymm1, %ymm2 ⸩),
      ([0xc4, 0xe2, 0x71, 0x8c, 0x17], ⸨instr| vpmaskmovd (%rdi), %xmm1, %xmm2 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x25, 0xd1], ⸨instr| vpmovsxdq %xmm1, %ymm2 ⸩),
      ([0xc4, 0xe2, 0x79, 0x30, 0xd1], ⸨instr| vpmovzxbw %xmm1, %xmm2 ⸩),
      ([0xc4, 0xc2, 0x7d, 0x32, 0xda], ⸨instr| vpmovzxbq %xmm10, %ymm3 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x35, 0x17], ⸨instr| vpmovzxdq (%rdi), %ymm2 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x78, 0xc8], ⸨instr| vpbroadcastb %xmm0, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x79, 0x79, 0xc8], ⸨instr| vpbroadcastw %xmm0, %xmm1 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x58, 0x0f], ⸨instr| vpbroadcastd (%rdi), %ymm1 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x59, 0xc8], ⸨instr| vpbroadcastq %xmm0, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x19, 0x0f], ⸨instr| vbroadcastsd (%rdi), %ymm1 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x5a, 0x0f], ⸨instr| vbroadcasti128 (%rdi), %ymm1 ⸩),
      ([0xc5, 0xf8, 0x77], ⸨instr| vzeroupper ⸩)] = true := by
  decide +kernel

/-- The VEX-encoded shuffles, inserts and extracts decode to the instructions that Kraken parses from
their text. LLVM's assembler gave the bytes. -/
theorem decodeX64_lane_forms :
    decodeAll [
      ([0xc5, 0xe8, 0x14, 0xcb], ⸨instr| vunpcklps %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xed, 0x14, 0xcb], ⸨instr| vunpcklpd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0x15, 0xcb], ⸨instr| vunpckhpd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xec, 0xc6, 0xcb, 0x4e], ⸨instr| vshufps $78, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xc6, 0x0f, 0x05], ⸨instr| vshufpd $5, (%rdi), %ymm2, %ymm1 ⸩),
      ([0xc5, 0xe9, 0x60, 0xcb], ⸨instr| vpunpcklbw %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xe9, 0x61, 0xcb], ⸨instr| vpunpcklwd %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xed, 0x62, 0xcb], ⸨instr| vpunpckldq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0x6c, 0xcb], ⸨instr| vpunpcklqdq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xe9, 0x68, 0xcb], ⸨instr| vpunpckhbw %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xe9, 0x69, 0xcb], ⸨instr| vpunpckhwd %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xed, 0x6a, 0xcb], ⸨instr| vpunpckhdq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0x41, 0x1d, 0x6d, 0xdd], ⸨instr| vpunpckhqdq %ymm13, %ymm12, %ymm11 ⸩),
      ([0xc5, 0xe9, 0x63, 0xcb], ⸨instr| vpacksswb %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xe9, 0x6b, 0xcb], ⸨instr| vpackssdw %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x2b, 0xcb], ⸨instr| vpackusdw %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x00, 0x0f], ⸨instr| vpshufb (%rdi), %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf9, 0x70, 0xca, 0xee], ⸨instr| vpshufd $238, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x36, 0xcb], ⸨instr| vpermd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0xfd, 0x00, 0xca, 0x4e], ⸨instr| vpermq $78, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0xfd, 0x01, 0xca, 0x44], ⸨instr| vpermpd $68, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x02, 0xcb, 0xf0], ⸨instr| vpblendd $240, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x69, 0x0c, 0xcb, 0x03], ⸨instr| vblendps $3, %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x4b, 0xcb, 0x40], ⸨instr| vblendvpd %ymm4, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x0f, 0xcb, 0x08], ⸨instr| vpalignr $8, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x46, 0xcb, 0x31], ⸨instr| vperm2i128 $49, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x06, 0xcb, 0x20], ⸨instr| vperm2f128 $32, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x38, 0xcb, 0x01], ⸨instr| vinserti128 $1, %xmm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x18, 0x0f, 0x01], ⸨instr| vinsertf128 $1, (%rdi), %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x7d, 0x39, 0xd1, 0x01], ⸨instr| vextracti128 $1, %ymm2, %xmm1 ⸩),
      ([0xc4, 0xe3, 0x7d, 0x19, 0x17, 0x01], ⸨instr| vextractf128 $1, %ymm2, (%rdi) ⸩),
      ([0xc4, 0xe3, 0x79, 0x17, 0x0f, 0x02], ⸨instr| vextractps $2, %xmm1, (%rdi) ⸩),
      ([0xc4, 0xe3, 0x79, 0x14, 0xc8, 0x03], ⸨instr| vpextrb $3, %xmm1, %eax ⸩),
      ([0xc4, 0xe3, 0x79, 0x14, 0x0f, 0x03], ⸨instr| vpextrb $3, %xmm1, (%rdi) ⸩),
      ([0xc4, 0xe3, 0x79, 0x16, 0xc9, 0x01], ⸨instr| vpextrd $1, %xmm1, %ecx ⸩),
      ([0xc4, 0xe3, 0xf9, 0x16, 0xc8, 0x01], ⸨instr| vpextrq $1, %xmm1, %rax ⸩),
      ([0xc4, 0xe3, 0x69, 0x22, 0xc9, 0x01], ⸨instr| vpinsrd $1, %ecx, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe3, 0xe9, 0x22, 0x4f, 0x08, 0x01], ⸨instr| vpinsrq $1, 8(%rdi), %xmm2, %xmm1 ⸩)] = true := by
  decide +kernel

/-- The VEX-encoded arithmetic, logic and comparisons decode to the instructions that Kraken parses from
their text. LLVM's assembler gave the bytes. -/
theorem decodeX64_arith_forms :
    decodeAll [
      ([0xc5, 0xed, 0xfc, 0xcb], ⸨instr| vpaddb %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xfd, 0xcb], ⸨instr| vpaddw %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xfe, 0xcb], ⸨instr| vpaddd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xd4, 0x0f], ⸨instr| vpaddq (%rdi), %ymm2, %ymm1 ⸩),
      ([0xc5, 0xe9, 0xfb, 0xcb], ⸨instr| vpsubq %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x40, 0xcb], ⸨instr| vpmulld %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xf4, 0xcb], ⸨instr| vpmuludq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xf6, 0xcb], ⸨instr| vpsadbw %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xde, 0xcb], ⸨instr| vpmaxub %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x3f, 0xcb], ⸨instr| vpmaxud %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xda, 0xcb], ⸨instr| vpminub %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x79, 0x41, 0xca], ⸨instr| vphminposuw %xmm2, %xmm1 ⸩),
      ([0xc5, 0xe9, 0x74, 0x0f], ⸨instr| vpcmpeqb (%rdi), %xmm2, %xmm1 ⸩),
      ([0xc5, 0xe9, 0x75, 0xcb], ⸨instr| vpcmpeqw %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xed, 0x76, 0xcb], ⸨instr| vpcmpeqd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x29, 0xcb], ⸨instr| vpcmpeqq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xe9, 0x64, 0xcb], ⸨instr| vpcmpgtb %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x37, 0xcb], ⸨instr| vpcmpgtq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x7d, 0x17, 0xc9], ⸨instr| vptest %ymm1, %ymm1 ⸩),
      ([0xc5, 0xed, 0xdb, 0xcb], ⸨instr| vpand %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xdf, 0xcb], ⸨instr| vpandn %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xed, 0xeb, 0xcb], ⸨instr| vpor %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0x41, 0x39, 0xef, 0xcf], ⸨instr| vpxor %xmm15, %xmm8, %xmm9 ⸩),
      ([0xc5, 0xed, 0x54, 0xcb], ⸨instr| vandpd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf8, 0x57, 0xc0], ⸨instr| vxorps %xmm0, %xmm0, %xmm0 ⸩),
      ([0xc5, 0xed, 0x57, 0xcb], ⸨instr| vxorpd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf5, 0x71, 0xf2, 0x04], ⸨instr| vpsllw $4, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf5, 0x72, 0xf2, 0x04], ⸨instr| vpslld $4, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf5, 0x73, 0xf2, 0x3f], ⸨instr| vpsllq $63, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf5, 0x71, 0xd2, 0x04], ⸨instr| vpsrlw $4, %ymm2, %ymm1 ⸩),
      ([0xc5, 0xf5, 0x72, 0xd2, 0x04], ⸨instr| vpsrld $4, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xc1, 0x25, 0x73, 0xd4, 0x01], ⸨instr| vpsrlq $1, %ymm12, %ymm11 ⸩),
      ([0xc5, 0xf1, 0x73, 0xda, 0x08], ⸨instr| vpsrldq $8, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xf5, 0x72, 0xe2, 0x1f], ⸨instr| vpsrad $31, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x6d, 0x47, 0xcb], ⸨instr| vpsllvd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0xed, 0x47, 0xcb], ⸨instr| vpsllvq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe2, 0x69, 0x45, 0xcb], ⸨instr| vpsrlvd %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe2, 0xed, 0x45, 0xcb], ⸨instr| vpsrlvq %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x6d, 0x44, 0xcb, 0x11], ⸨instr| vpclmulqdq $17, %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x69, 0x44, 0x0f, 0x00], ⸨instr| vpclmulqdq $0, (%rdi), %xmm2, %xmm1 ⸩),
      ([0xc5, 0xeb, 0x58, 0xcb], ⸨instr| vaddsd %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xeb, 0x5c, 0x0f], ⸨instr| vsubsd (%rdi), %xmm2, %xmm1 ⸩),
      ([0xc5, 0xeb, 0x59, 0xcb], ⸨instr| vmulsd %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xeb, 0x5e, 0xcb], ⸨instr| vdivsd %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc5, 0xed, 0x5c, 0xcb], ⸨instr| vsubpd %ymm3, %ymm2, %ymm1 ⸩),
      ([0xc4, 0xe3, 0x69, 0x0b, 0xcb, 0x09], ⸨instr| vroundsd $9, %xmm3, %xmm2, %xmm1 ⸩),
      ([0xc4, 0xe1, 0xfb, 0x2c, 0xc1], ⸨instr| vcvttsd2si %xmm1, %rax ⸩),
      ([0xc5, 0xf9, 0x2e, 0x0f], ⸨instr| vucomisd (%rdi), %xmm1 ⸩)] = true := by
  decide +kernel

/-- Forms next to the accepted ones are rejected: `lock` with a register destination, with `add` and
before a load; `xchg` of two registers; a `0x0F 0xAE` form that is not `sfence`; `bt` with a memory
operand and the other forms of its group; `movslq` without `REX.W`; `decw` of memory. -/
theorem decodeX64_rejects_scalar :
    rejectsAll [
      [0xF0, 0x48, 0xFF, 0xC0], [0xF0, 0x48, 0x01, 0x07], [0xF0, 0x48, 0x8B, 0x07], [0x48, 0x87, 0xC8],
      [0x0F, 0xAE, 0xF0], [0x0F, 0xBA, 0x20, 0x07], [0x0F, 0xBA, 0xE8, 0x07], [0x63, 0xD1],
      [0x66, 0xFF, 0x08]] = true := by
  decide +kernel

/-- A `ud2` decodes only as the bare `0F 0B`: with a REX prefix or a legacy prefix it is rejected. -/
theorem decodeX64_rejects_prefixed_ud2 :
    rejectsAll ((List.range 16).map fun n => [(0x40 + n).toUInt8, 0x0F, 0x0B]) = true ∧
    rejectsAll ([0x66, 0xF3, 0xF0, 0xF2, 0x67, 0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65].map
      fun p => [p, 0x0F, 0x0B]) = true := by
  decide +kernel

/-- VEX encodings that no case of the decoder lists are rejected: `vzeroall`; `vpmovzxbq` from memory,
with `VEX.L = 0`, with `VEX.W = 1` and with a register in `VEX.vvvv`; `andn` with `VEX.L = 1`; a REX or
a `0x66` prefix before VEX; the opcode map 4; `vaddps`; and the EVEX prefix `0x62`. -/
theorem decodeX64_rejects_vex :
    rejectsAll [
      [0xC5, 0xFC, 0x77], [0xC4, 0xE2, 0x7D, 0x32, 0x00], [0xC4, 0xE2, 0x79, 0x32, 0xC0],
      [0xC4, 0xE2, 0xFD, 0x32, 0xC0], [0xC4, 0xE2, 0x75, 0x32, 0xC0], [0xC4, 0xE2, 0xF4, 0xF2, 0x07],
      [0x48, 0xC5, 0xF8, 0x77], [0x66, 0xC5, 0xF8, 0x77], [0xC4, 0xE4, 0x7D, 0x32, 0xC0],
      [0xC5, 0xF4, 0x58, 0xC2], [0x62, 0xF1, 0x7C, 0x48, 0x10, 0x07]] = true := by
  decide +kernel

/-- Encodings of the classes that the decoder does not read are rejected: legacy SSE (`movups`, `pxor`,
`movsd`), MMX, x87 (`fldz`), the address-size prefix, a segment override, `rep stosq`, `repne`,
`cpuid`, `syscall` and `endbr64`. -/
theorem decodeX64_rejects_unsupported :
    rejectsAll [
      [0x0F, 0x10, 0x07], [0x66, 0x0F, 0xEF, 0xC0], [0xF2, 0x0F, 0x10, 0x07], [0x0F, 0x6F, 0x07],
      [0xD9, 0xEE], [0x67, 0x48, 0x8B, 0x07], [0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0],
      [0xF3, 0x48, 0xAB], [0xF2, 0x48, 0xA7], [0x0F, 0xA2], [0x0F, 0x05], [0xF3, 0x0F, 0x1E, 0xFA]] = true := by
  decide +kernel

/-- The linker's relaxation of a thread-local access, `data16 data16 data16 mov %fs:0, %rax`, is
rejected in place of `leaq x@TLSLD(%rip), %rdi; callq __tls_get_addr@PLT`, whatever the label
addresses and the external labels of the specification are. -/
theorem matchX64Program_rejects_relaxed_tls (lookupLabel : Label → Option Nat) (allowExt : Label → Bool) :
    (NativeRustc.Binary.X64.matchX64Program
      (ByteArray.mk #[0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]) 0x1000
      [.instr ⸨instr| leaq x@TLSLD(%rip), %rdi ⸩, .instr ⸨instr| callq __tls_get_addr@PLT ⸩]
      lookupLabel allowExt).isOk = false := by
  rfl

/-- The controls for the two rejections: the unrelaxed pair matches when its labels are external, and the
`movabsq` alone matches its 10 bytes. -/
theorem matchX64Program_tls_controls :
    (NativeRustc.Binary.X64.matchX64Program
      (ByteArray.mk #[0x48, 0x8D, 0x3D, 0, 0, 0, 0, 0xE8, 0, 0, 0, 0]) 0x1000
      [.instr ⸨instr| leaq x@TLSLD(%rip), %rdi ⸩, .instr ⸨instr| callq __tls_get_addr@PLT ⸩]
      (fun _ => none) fun _ => true).isOk = true ∧
    (NativeRustc.Binary.X64.matchX64Program
      (ByteArray.mk #[0x48, 0xB8, 0, 0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04]) 0x1000
      [.instr ⸨instr| movabsq $327434993966409216, %rax ⸩] (fun _ => none) fun _ => true).isOk = true := by
  decide +kernel

/-- Half of that relaxation is rejected: the call to `__tls_get_addr` does not match the last 5 of the
12 bytes when the first 7 end another instruction, here the immediate of a `movabsq`. -/
theorem matchX64Program_rejects_half_relaxed_tls (lookupLabel : Label → Option Nat) (allowExt : Label → Bool) :
    (NativeRustc.Binary.X64.matchX64Program
      (ByteArray.mk #[0x48, 0xB8, 0, 0x66, 0x66, 0x66, 0x64, 0x48, 0x8B, 0x04, 0x25, 0, 0, 0, 0]) 0x1000
      [.instr ⸨instr| movabsq $327434993966409216, %rax ⸩, .instr ⸨instr| callq __tls_get_addr@PLT ⸩]
      lookupLabel allowExt).isOk = false := by
  rfl

/-- A `%rip`-relative operand of a VEX instruction matches only at its label's address:
`vmovdqa tbl(%rip), %ymm0` at `0x1000`, whose displacement gives `0x2000`. -/
theorem x64InstrMatches_vex_rip :
    let run (tbl : Nat) : Bool := (NativeRustc.Binary.X64.matchX64Program
      (ByteArray.mk #[0xC5, 0xFD, 0x6F, 0x05, 0xF8, 0x0F, 0, 0]) 0x1000
      [.instr ⸨instr| vmovdqa tbl(%rip), %ymm0 ⸩]
      (fun l => if l == "tbl" then some tbl else none) fun _ => false).isOk
    run 0x2000 = true ∧ run 0x2020 = false := by
  decide +kernel

/-- Negative kernel regression: every other `0x66`-prefixed form stays rejected: with `REX.W`, the
load `mov r16, r/m16`, a repeated prefix, `add r/m16, r16`, and a register destination for MOV.
Group `0x83` accepts only the 16-bit compare and `xor`. -/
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

end NativeRustcX64.BinaryTest
