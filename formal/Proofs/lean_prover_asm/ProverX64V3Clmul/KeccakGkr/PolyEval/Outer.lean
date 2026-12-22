module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Contract
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import Elf.X64.Sym.Tactic
public meta import Elf.X64.Sym.Tactic
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.PolyEvalNew

/-!
# `PolyEval::new`'s blocks around the chunks, symbolically

Each block outside the chunk's `byte_sums` (`ChunkSym`) runs once in the symbolic executor. The
regions: 0 the function's stack, from `frameBytes` below the entry's RSP to its return address
(`6600` bytes; the frame's RSP is at offset 8), 1 to 4 the GOT slots of `gotSyms`, and for `b19`
5 the `Vec` at `out` (whose address is the word at offset 152).

- `b0` (from `eS`): the pushes, RBX `out`, RDX `8 n_bytes`, RDI the powers' `Vec` at offset 376,
  and the call of `powers`.
- `b1`: the size check of the powers' length (at offset 392); `b2`, `b3`: `handle_error(0, ..)`;
  `b22`, `b3`: `handle_error(8, size)` after a failed `malloc`.
- `b5`, `b10`: `out` saved at 152, the empty table vector; `b6`, `b7`, `b8`: `malloc` of
  `6144 n_bytes` bytes, its pointer at 24, the count at 32; `b11`: the loop's start.
- `b12`: chunk `c` (RAX): its slots at 352 to 368, the table zeroed by `memset`; `b17`: the table
  moved out by `memmove`; `b18`: the next chunk.
- `b19`: the `Vec` written at `out`; `b20`: the epilogue and the tail call of `free` on the powers'
  buffer; `b21`: the epilogue and the return.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.PolyEvalNew

set_option Elab.async false

@[expose] public section

/-- The stack region: from `frameBytes` below the entry's RSP through its return address. -/
def stackBytes : Nat := 6600

/-- The regions' sizes and the GOT slots' labels. -/
def baseS (rsp : Int) (extra : List Nat) (aliases : List (Sym × Nat × Int)) : SState :=
  let S := init ([stackBytes, 8, 8, 8, 8] ++ extra) [(.rsp, .ptr 0 rsp)] [] []
    ([(.label "malloc@GOTPCREL", 1, 0), (.label "memset@GOTPCREL", 2, 0),
      (.label "memmove@GOTPCREL", 3, 0), (.label "free@GOTPCREL", 4, 0)] ++ aliases)
  ((S.withKnownBytes 1 0 8 (.label "malloc")).withKnownBytes 2 0 8 (.label "memset")
    |>.withKnownBytes 3 0 8 (.label "memmove")).withKnownBytes 4 0 8 (.label "free")

/-- At the entry. -/
def eS : SState := baseS frameBytes [] []

/-- In the frame. -/
def fS : SState := baseS 8 [] []

/-- In the frame, with `out` (the word at offset 152) region 5. -/
def oS : SState := baseS 8 [24] [(.load 0 152 8, 5, 0)]

end

sym_part p0 := exec b0 eS
sym_part p1 := exec b1 fS
sym_part p2 := exec b2 fS
sym_part p3 := exec b3 fS
sym_part p5 := exec b5 fS
sym_part p6 := exec b6 fS
sym_part p7 := exec b7 fS
sym_part p8 := exec b8 fS
sym_part p10 := exec b10 fS
sym_part p11 := exec b11 fS
sym_part p12 := exec b12 fS
sym_part p17 := exec b17 fS
sym_part p18 := exec b18 fS
sym_part p19 := exec b19 oS
sym_part p20 := exec b20 fS
sym_part p21 := exec b21 fS
sym_part p22 := exec b22 fS

public section

/-- The callee-saved registers but RBX, which the blocks keep. -/
abbrev keptRegs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- The frame's saved registers: each register's slot. -/
abbrev savedAt : List (Reg64 × Nat) :=
  [(.rbx, 6544), (.r12, 6552), (.r13, 6560), (.r14, 6568), (.r15, 6576), (.rbp, 6584)]

/-- The powers' length, at offset 392. -/
abbrev lenS : Sym := .load 0 392 8

/-- The largest length whose tables' bytes fit in `isize`. -/
@[expose] def maxLen : Nat := 12009599006321327

theorem p0_exit : p0.exit = .call powersSym := by decide +kernel
theorem p0_mem : p0.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 2448, 8, .lit 0⟩] ++
    savedAt.map fun q ↦ ⟨0, q.2, 8, .reg q.1⟩ := by decide +kernel
theorem p0_find : ∀ q ∈ savedAt, ∀ i < 8, findWrite 0 (q.2 + i) p0.out.mem = some (.reg q.1, i) := by
  decide +kernel
theorem p0_writes : p0.out.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 6592)) = true := by
  decide +kernel
theorem p0_regs : p0.out.reg .rsp = some (.ptr 0 0) ∧ p0.out.reg .rdi = some (.ptr 0 376) ∧
    p0.out.reg .rsi = some (.reg .rsi) ∧
    p0.out.reg .rdx = some (.bin .shl .W64 (.reg .rdx) (.lit 3)) ∧
    p0.out.reg .rbx = some (.reg .rdi) ∧ ∀ r ∈ keptRegs, p0.out.reg r = some (.reg r) := by
  decide +kernel

theorem p1_exit : p1.exit = .cond ((SBool.cmp .ult .W64 lenS (.lit maxLen)).or
    (SBool.cmp .eq .W64 lenS (.lit maxLen))) label_5 := by decide +kernel
theorem p1_mem : p1.out.mem = [⟨0, 16, 8, .load 0 384 8⟩] := by decide +kernel
theorem p1_regs : p1.out.reg .rsp = some (.ptr 0 8) ∧ p1.out.reg .rbx = some (.reg .rbx) ∧
    p1.out.reg .r14 = some (.bin .shr .W64 lenS (.lit 3)) ∧
    p1.out.reg .rsi = some (.bin .add .W64 (.bin .shl .W64 (.bin .shr .W64 lenS (.lit 3)) (.lit 11))
      (.bin .mul .W64 (.bin .shl .W64 (.bin .shr .W64 lenS (.lit 3)) (.lit 11)) (.lit 2))) := by
  decide +kernel

theorem p2_exit : p2.exit = .fall := by decide +kernel
theorem p2_mem : p2.out.mem = [] := by decide +kernel
theorem p2_rsp : p2.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p3_exit : p3.exit = .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" := by decide +kernel

theorem p5_exit : p5.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0))
    label_6 := by decide +kernel
theorem p5_mem : p5.out.mem = [⟨0, 152, 8, .reg .rbx⟩] := by decide +kernel
theorem p5_regs : ∀ r ∈ [Reg64.rsp, .rsi, .r14], p5.out.reg r = fS.reg r := by decide +kernel

theorem p6_exit : p6.exit = .call "malloc" := by decide +kernel
theorem p6_mem : p6.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p6_regs : p6.out.reg .rsp = some (.ptr 0 0) ∧ p6.out.reg .rdi = some (.reg .rsi) ∧
    p6.out.reg .rbx = some (.reg .rsi) ∧ p6.out.reg .r14 = some (.reg .r14) := by decide +kernel

theorem p7_exit : p7.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))
    label_17 := by decide +kernel
theorem p7_mem : p7.out.mem = [⟨0, 24, 8, .reg .rax⟩, ⟨0, 32, 8, .reg .r14⟩] := by decide +kernel
theorem p7_regs : ∀ r ∈ [Reg64.rsp, .rbx, .r14], p7.out.reg r = fS.reg r := by decide +kernel

theorem p8_exit : p8.exit = .cond (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14))
    (.lit 0))) label_8 := by decide +kernel
theorem p8_mem : p8.out.mem = [] := by decide +kernel
theorem p8_regs : ∀ r ∈ [Reg64.rsp, .r14], p8.out.reg r = fS.reg r := by decide +kernel

theorem p10_exit : p10.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0))
    label_14 := by decide +kernel
theorem p10_mem : p10.out.mem = [⟨0, 32, 8, .lit 0⟩, ⟨0, 24, 8, .lit 8⟩] := by decide +kernel
theorem p10_regs : ∀ r ∈ [Reg64.rsp, .r14], p10.out.reg r = fS.reg r := by decide +kernel

theorem p11_exit : p11.exit = .fall := by decide +kernel
theorem p11_mem : p11.out.mem = [⟨0, 160, 8, .reg .r14⟩] := by decide +kernel
theorem p11_regs : p11.out.reg .rsp = some (.ptr 0 8) ∧ p11.out.reg .rax = some (.lit 0) ∧
    p11.out.reg .rbx = some (.ptr 0 400) ∧ p11.out.reg .r14 = some (.reg .r14) := by decide +kernel

/-- Chunk `c`'s `3 c`. -/
abbrev c3 : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))

/-- Chunk `c`'s weights: the powers' buffer plus `192 c`. -/
abbrev wS : Sym := .bin .add .W64 (.load 0 16 8) (.bin .shl .W64 c3 (.lit 6))

theorem p12_exit : p12.exit = .call "memset" := by decide +kernel
theorem p12_mem : p12.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 352, 8, wS⟩, ⟨0, 360, 8, c3⟩,
    ⟨0, 368, 8, .reg .rax⟩] := by decide +kernel
theorem p12_regs : p12.out.reg .rsp = some (.ptr 0 0) ∧ p12.out.reg .rdi = some (.reg .rbx) ∧
    p12.out.reg .rsi = some (.lit 0) ∧ p12.out.reg .rdx = some (.lit 6144) ∧
    p12.out.reg .r14 = some (.bin .shl .W64 c3 (.lit 6)) ∧ p12.out.reg .r15 = some (.load 0 16 8) ∧
    p12.out.reg .rbx = some (.reg .rbx) := by decide +kernel

theorem p17_exit : p17.exit = .call "memmove" := by decide +kernel
theorem p17_mem : p17.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p17_regs : p17.out.reg .rsp = some (.ptr 0 0) ∧
    p17.out.reg .rdi = some (.bin .add .W64 (.load 0 24 8) (.bin .shl .W64 (.load 0 360 8) (.lit 11))) ∧
    p17.out.reg .rsi = some (.ptr 0 400) ∧ p17.out.reg .rdx = some (.lit 6144) ∧
    p17.out.reg .rbx = some (.ptr 0 400) ∧ p17.out.reg .r14 = some (.reg .r14) := by decide +kernel

theorem p18_exit : p18.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 368 8) (.lit 1))
    (.reg .r14))) label_9 := by decide +kernel
theorem p18_mem : p18.out.mem = [] := by decide +kernel
theorem p18_regs : p18.out.reg .rsp = some (.ptr 0 8) ∧
    p18.out.reg .rax = some (.bin .add .W64 (.load 0 368 8) (.lit 1)) ∧
    p18.out.reg .rbx = some (.reg .rbx) ∧ p18.out.reg .r14 = some (.reg .r14) := by decide +kernel

theorem p19_exit : p19.exit = .cond (.cmp .eq .W64 (.load 0 376 8) (.lit 0)) label_20 := by
  decide +kernel
theorem p19_mem : p19.out.mem = [⟨5, 16, 8, .reg .r14⟩, ⟨5, 8, 8, .load 0 24 8⟩,
    ⟨5, 0, 8, .load 0 32 8⟩] := by decide +kernel
theorem p19_regs : p19.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem p20_exit : p20.exit = .jump "free" := by decide +kernel
theorem p20_mem : p20.out.mem = [] := by decide +kernel
theorem p20_regs : p20.out.reg .rsp = some (.ptr 0 6592) ∧ p20.out.reg .rdi = some (.load 0 384 8) ∧
    ∀ q ∈ savedAt, p20.out.reg q.1 = some (.load 0 q.2 8) := by decide +kernel

theorem p21_exit : p21.exit = .ret (.load 0 6592 8) := by decide +kernel
theorem p21_mem : p21.out.mem = [] := by decide +kernel
theorem p21_regs : p21.out.reg .rsp = some (.ptr 0 6600) ∧
    ∀ q ∈ savedAt, p21.out.reg q.1 = some (.load 0 q.2 8) := by decide +kernel

theorem p22_exit : p22.exit = .jump label_18 := by decide +kernel
theorem p22_mem : p22.out.mem = [] := by decide +kernel
theorem p22_regs : p22.out.reg .rsp = some (.ptr 0 8) ∧ p22.out.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b5Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b10Offset := by decide +kernel
theorem label_8_eq : label_8Offset = b11Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b12Offset := by decide +kernel
theorem label_14_eq : label_14Offset = b19Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b22Offset := by decide +kernel
theorem label_18_eq : label_18Offset = b3Offset := by decide +kernel
theorem label_20_eq : label_20Offset = b21Offset := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
