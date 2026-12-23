module

public import ProverX64V3Clmul.Shim.Drop.Env
public meta import ProverX64V3Clmul.Shim.Drop.Env
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramProgramProgram
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramProgramProgram
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintHashMap

/-!
# The `Program` drop: its blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<isa::program::Program>`, ingested as
`ProverX64V3Clmul.Isa.ProgramProgramProgram`. Its frame (`pF`): six pushes and 24 bytes of locals:
the program's address at `8(%rsp)` and the outer `Vec`'s length of `bytecode.blocks` at `16(%rsp)`
(frame offsets `16` and `24`). The program stays in R13 until `bytecode.blocks`. The blocks:

- `b0`: the prologue, `prog`'s capacity tested; `b1`: `prog`'s buffer freed;
- `b2`: the hint map's drop called on the map at `72`;
- `b3`, `b4`: `fn_ranges`' length and buffer, the loop's start (R15 eight bytes into the first
  element, RBX the elements left, R12 `free`); the loop: `b7` tests the element's `String`'s
  capacity, `b8` frees its buffer, `b9` jumps on, `b6` moves to the next element (`b5` is padding);
- `b10`, `b11`: `fn_ranges`' buffer; `b12`, `b13`: `src_lines`'; `b14`, `b15`: `stacked_bytecode`';
- `b16`, `b17`: `bytecode.blocks`' buffer (R14) and length (`16(%rsp)`), the program at `8(%rsp)`,
  the outer loop's start (R13 the index, RBP `free`); the outer loop: `b20` reads the inner `Vec`
  (R15 its buffer, R12 its length, RBX the outer buffer); the inner loop (`b24`, `b25`, `b26`, `b23`,
  as the first, R14 the cursor sixteen bytes into the element, RBP `free`), `b21` its start; `b28`
  tests the inner `Vec`'s capacity, `b29` frees its buffer, `b30` jumps on, `b19` moves to the next
  inner `Vec` (`b18`, `b22`, `b27` are padding);
- `b31`: the outer buffer's capacity; `b32` frees it by a tail call, `b33` returns.

The states each block starts in, and the facts of each run, checked by the kernel.
-/

namespace ProverX64V3Clmul.Shim.Drop.Prog

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Isa.ProgramProgramProgram

@[expose] public section

/-- The drop's frame: six pushes and 24 bytes of locals. -/
abbrev pF : Fr := ⟨72, 24, [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]⟩

/-- The hint map's drop. -/
abbrev hintsLabel : Label := ProverX64V3Clmul.Isa.IsaRHintHashMap.entryLabel

/-- `free`'s GOT slot as a region `r` that holds `free`'s address. -/
def withGot (S : SState) (r : Nat) : SState := S.withKnownBytes r 0 8 (.label "free")

/-- The entry: region 0 the frame, region 1 the program's 216 bytes. -/
def eS : SState := init [88, 216] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]

/-- The program at R13. -/
def pS : SState := init [88, 216] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

/-- The program at R13, region 2 `free`'s GOT slot. -/
def pgS : SState :=
  withGot (init [88, 216, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]) 2

/-- No region but the frame. -/
abbrev nS : SState := frS 88

/-- Region 1 `free`'s GOT slot. -/
def gS : SState := withGot (init [88, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]) 1

/-- An element's `Vec` (capacity, buffer): region 1, the cursor `cur` at its buffer, `fr` `free`. -/
abbrev lS (cur fr : Reg64) : SState := curS 88 cur fr

/-- RBP `free`. -/
def bS : SState := init [88] [(.rsp, .ptr 0 8), (.rbp, .label "free")]

/-- The outer element's address computed from the index R13 and the buffer in `r`. -/
abbrev oAddr (r : Reg64) : Sym :=
  .bin .add .W64 (.reg r) (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 8))

/-- The outer element (24 bytes), region 1, at R14 + 24 R13. -/
def oS : SState := init [88, 24] [(.rsp, .ptr 0 8)] [] [] [(oAddr .r14, 1, 0)]

/-- The outer element, region 1, at RBX + 24 R13. -/
def oS2 : SState := init [88, 24] [(.rsp, .ptr 0 8)] [] [] [(oAddr .rbx, 1, 0)]

/-- The end: region 1 the program, its address at RSP + 8, region 2 `free`'s GOT slot. -/
def tS : SState :=
  withGot (init [88, 216, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 16 8, 1, 0), (.label "free@GOTPCREL", 2, 0)]) 2

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 pgS
sym_part q2 := exec b2 pS
sym_part q3 := exec b3 pS
sym_part q4 := exec b4 gS
sym_part q5 := exec b5 nS
sym_part q6 := exec b6 nS
sym_part q7 := exec b7 (lS .r15 .r12)
sym_part q8 := exec b8 (lS .r15 .r12)
sym_part q9 := exec b9 nS
sym_part q10 := exec b10 pS
sym_part q11 := exec b11 pgS
sym_part q12 := exec b12 pS
sym_part q13 := exec b13 pgS
sym_part q14 := exec b14 pS
sym_part q15 := exec b15 pgS
sym_part q16 := exec b16 pS
sym_part q17 := exec b17 gS
sym_part q18 := exec b18 nS
sym_part q19 := exec b19 nS
sym_part q20 := exec b20 oS
sym_part q21 := exec b21 nS
sym_part q22 := exec b22 nS
sym_part q23 := exec b23 nS
sym_part q24 := exec b24 (lS .r14 .rbp)
sym_part q25 := exec b25 (lS .r14 .rbp)
sym_part q26 := exec b26 nS
sym_part q27 := exec b27 nS
sym_part q28 := exec b28 oS2
sym_part q29 := exec b29 bS
sym_part q30 := exec b30 nS
sym_part q31 := exec b31 tS
sym_part q32 := exec b32 q31.out
sym_part q33 := exec b33 nS

public section

/-- The test of the word at `o` of region `r` against zero, by `cmpq $0`. -/
abbrev cz (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The test of the word at `o` of region `r` against zero, by `testq x, x`. -/
abbrev tz (r o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load r o 8) (.load r o 8)) (.lit 0)

/-- A count one less, tested against zero. -/
abbrev dz (r : Reg64) : SBool := .cmp .eq .W64 (.bin .sub .W64 (.reg r) (.lit 1)) (.lit 0)

/-! ## The prologue -/

theorem q0_exit : q0.exit = .cond (cz 1 0) label_2 := by decide +kernel
theorem q0_find : ∀ x ∈ pF.saved, ∀ j < 8, findWrite 0 (x.2 + j) q0.out.mem = some (.reg x.1, j) := by
  decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ pF.P + 8 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 8) ∧ q0.out.reg .r13 = some (.ptr 1 0) := by decide +kernel

/-! ## The calls of `free` on a field's buffer, and the hint map's drop -/

theorem q1_exit : q1.exit = .call "free" := by decide +kernel
theorem q1_mem : q1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 0) ∧ q1.out.reg .rdi = some (.load 1 8 8) := by decide +kernel
theorem q1_keeps : keeps pgS q1.out = true := by decide +kernel

theorem q2_exit : q2.exit = .call hintsLabel := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧ q2.out.reg .rdi = some (.ptr 1 72) := by decide +kernel
theorem q2_keeps : keeps pS q2.out = true := by decide +kernel

theorem q11_exit : q11.exit = .call "free" := by decide +kernel
theorem q11_mem : q11.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q11_regs : q11.out.reg .rsp = some (.ptr 0 0) ∧ q11.out.reg .rdi = some (.reg .r14) := by decide +kernel
theorem q11_keeps : keeps pgS q11.out = true := by decide +kernel

theorem q13_exit : q13.exit = .call "free" := by decide +kernel
theorem q13_mem : q13.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q13_regs : q13.out.reg .rsp = some (.ptr 0 0) ∧ q13.out.reg .rdi = some (.load 1 56 8) := by
  decide +kernel
theorem q13_keeps : keeps pgS q13.out = true := by decide +kernel

theorem q15_exit : q15.exit = .call "free" := by decide +kernel
theorem q15_mem : q15.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q15_regs : q15.out.reg .rsp = some (.ptr 0 0) ∧ q15.out.reg .rdi = some (.load 1 136 8) := by
  decide +kernel
theorem q15_keeps : keeps pgS q15.out = true := by decide +kernel

/-! ## The tests of a field's capacity -/

/-- The registers the blocks between the loops keep. -/
abbrev pRegs : List Reg64 := [.rsp, .rbx, .rbp, .r12, .r13, .r14, .r15]

theorem q10_exit : q10.exit = .cond (cz 1 24) label_9 := by decide +kernel
theorem q12_exit : q12.exit = .cond (cz 1 48) label_11 := by decide +kernel
theorem q14_exit : q14.exit = .cond (cz 1 128) label_13 := by decide +kernel
theorem q10_14 : q10.out.mem = [] ∧ q12.out.mem = [] ∧ q14.out.mem = [] ∧
    ∀ r ∈ pRegs, q10.out.reg r = pS.reg r ∧ q12.out.reg r = pS.reg r ∧ q14.out.reg r = pS.reg r := by
  decide +kernel

/-! ## `fn_ranges`' loop -/

theorem q3_exit : q3.exit = .cond (tz 1 40) label_7 := by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_regs : q3.out.reg .rsp = some (.ptr 0 8) ∧ q3.out.reg .r13 = some (.ptr 1 0) ∧
    q3.out.reg .r14 = some (.load 1 32 8) ∧ q3.out.reg .rbx = some (.load 1 40 8) := by decide +kernel

theorem q4_exit : q4.exit = .jump label_4 := by decide +kernel
theorem q4_mem : q4.out.mem = [] := by decide +kernel
theorem q4_regs : q4.out.reg .rsp = some (.ptr 0 8) ∧ q4.out.reg .r15 = some (.bin .add .W64 (.reg .r14) (.lit 8)) ∧
    q4.out.reg .r12 = some (.label "free") ∧ ∀ r ∈ [Reg64.rbx, .r13, .r14], q4.out.reg r = some (.reg r) := by
  decide +kernel

/-- The registers the first loop keeps. -/
abbrev l1Regs : List Reg64 := [.rsp, .rbx, .r12, .r13, .r14, .r15]

theorem q5_exit : q5.exit = .fall := by decide +kernel
theorem q5_mem : q5.out.mem = [] := by decide +kernel
theorem q5_regs : ∀ r ∈ pRegs, q5.out.reg r = nS.reg r := by decide +kernel

theorem q6_exit : q6.exit = .cond (dz .rbx) label_7 := by decide +kernel
theorem q6_mem : q6.out.mem = [] := by decide +kernel
theorem q6_regs : q6.out.reg .r15 = some (.bin .add .W64 (.lit 32) (.reg .r15)) ∧
    q6.out.reg .rbx = some (.bin .sub .W64 (.reg .rbx) (.lit 1)) := by decide +kernel
theorem q6_keep : ∀ r ∈ [Reg64.rsp, .r12, .r13, .r14], q6.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by
  decide +kernel

theorem q7_exit : q7.exit = .cond (cz 1 0) label_6 := by decide +kernel
theorem q7_mem : q7.out.mem = [] := by decide +kernel
theorem q7_keep : ∀ r ∈ [Reg64.rsp, .r15, .rbx, .r12, .r13, .r14],
    q7.out.reg r = (lS .r15 .r12).reg r ∧ ((lS .r15 .r12).reg r).isSome = true := by decide +kernel

theorem q8_exit : q8.exit = .call "free" := by decide +kernel
theorem q8_mem : q8.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q8_regs : q8.out.reg .rsp = some (.ptr 0 0) ∧ q8.out.reg .rdi = some (.load 1 8 8) := by decide +kernel
theorem q8_keeps : keeps (lS .r15 .r12) q8.out = true := by decide +kernel

theorem q9_exit : q9.exit = .jump label_6 := by decide +kernel
theorem q9_mem : q9.out.mem = [] := by decide +kernel
theorem q9_keep : ∀ r ∈ [Reg64.rsp, .r15, .rbx, .r12, .r13, .r14],
    q9.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by decide +kernel

/-! ## `bytecode.blocks`' loops -/

theorem q16_exit : q16.exit = .cond (tz 1 168) label_23 := by decide +kernel
theorem q16_find16 : ∀ j < 8, findWrite 0 (16 + j) q16.out.mem = some (.ptr 1 0, j) := by decide +kernel
theorem q16_find24 : ∀ j < 8, findWrite 0 (24 + j) q16.out.mem = some (.load 1 168 8, j) := by decide +kernel
theorem q16_written : ∀ w ∈ q16.out.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 8 + pF.L := by decide +kernel
theorem q16_regs : q16.out.reg .rsp = some (.ptr 0 8) ∧ q16.out.reg .r14 = some (.load 1 160 8) := by
  decide +kernel

theorem q17_exit : q17.exit = .jump label_15 := by decide +kernel
theorem q17_mem : q17.out.mem = [] := by decide +kernel
theorem q17_regs : q17.out.reg .rsp = some (.ptr 0 8) ∧ q17.out.reg .r13 = some (.lit 0) ∧
    q17.out.reg .rbp = some (.label "free") ∧ q17.out.reg .r14 = some (.reg .r14) := by decide +kernel

theorem q18_exit : q18.exit = .fall := by decide +kernel
theorem q18_mem : q18.out.mem = [] := by decide +kernel
theorem q18_regs : ∀ r ∈ pRegs, q18.out.reg r = nS.reg r := by decide +kernel

theorem q19_exit : q19.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.load 0 24 8))
    label_23 := by decide +kernel
theorem q19_mem : q19.out.mem = [] := by decide +kernel
theorem q19_regs : q19.out.reg .rsp = some (.ptr 0 8) ∧
    q19.out.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rbp, .r14], q19.out.reg r = some (.reg r) := by decide +kernel

theorem q20_exit : q20.exit = .cond (tz 1 16) label_20 := by decide +kernel
theorem q20_mem : q20.out.mem = [] := by decide +kernel
theorem q20_regs : q20.out.reg .rsp = some (.ptr 0 8) ∧ q20.out.reg .r15 = some (.load 1 8 8) ∧
    q20.out.reg .r12 = some (.load 1 16 8) ∧ q20.out.reg .rbx = some (.reg .r14) ∧
    ∀ r ∈ [Reg64.rbp, .r13, .r14], q20.out.reg r = some (.reg r) := by decide +kernel

theorem q21_exit : q21.exit = .jump label_17 := by decide +kernel
theorem q21_mem : q21.out.mem = [] := by decide +kernel
theorem q21_regs : q21.out.reg .rsp = some (.ptr 0 8) ∧
    q21.out.reg .r14 = some (.bin .add .W64 (.reg .r15) (.lit 16)) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], q21.out.reg r = some (.reg r) := by decide +kernel

theorem q22_exit : q22.exit = .fall := by decide +kernel
theorem q22_mem : q22.out.mem = [] := by decide +kernel
theorem q22_regs : ∀ r ∈ pRegs, q22.out.reg r = nS.reg r := by decide +kernel

theorem q23_exit : q23.exit = .cond (dz .r12) label_20 := by decide +kernel
theorem q23_mem : q23.out.mem = [] := by decide +kernel
theorem q23_regs : q23.out.reg .r14 = some (.bin .add .W64 (.lit 32) (.reg .r14)) ∧
    q23.out.reg .r12 = some (.bin .sub .W64 (.reg .r12) (.lit 1)) := by decide +kernel
theorem q23_keep : ∀ r ∈ [Reg64.rsp, .rbp, .r13, .r15, .rbx, .rbp], q23.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by
  decide +kernel

theorem q24_exit : q24.exit = .cond (cz 1 0) label_19 := by decide +kernel
theorem q24_mem : q24.out.mem = [] := by decide +kernel
theorem q24_keep : ∀ r ∈ [Reg64.rsp, .r14, .r12, .rbp, .r13, .r15, .rbx, .rbp],
    q24.out.reg r = (lS .r14 .rbp).reg r ∧ ((lS .r14 .rbp).reg r).isSome = true := by decide +kernel

theorem q25_exit : q25.exit = .call "free" := by decide +kernel
theorem q25_mem : q25.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q25_regs : q25.out.reg .rsp = some (.ptr 0 0) ∧ q25.out.reg .rdi = some (.load 1 8 8) := by
  decide +kernel
theorem q25_keeps : keeps (lS .r14 .rbp) q25.out = true := by decide +kernel

theorem q26_exit : q26.exit = .jump label_19 := by decide +kernel
theorem q26_mem : q26.out.mem = [] := by decide +kernel
theorem q26_keep : ∀ r ∈ [Reg64.rsp, .r14, .r12, .rbp, .r13, .r15, .rbx, .rbp],
    q26.out.reg r = nS.reg r ∧ (nS.reg r).isSome = true := by decide +kernel

theorem q27_exit : q27.exit = .fall := by decide +kernel
theorem q27_mem : q27.out.mem = [] := by decide +kernel
theorem q27_regs : ∀ r ∈ pRegs, q27.out.reg r = nS.reg r := by decide +kernel

theorem q28_exit : q28.exit = .cond (cz 1 0) label_22 := by decide +kernel
theorem q28_mem : q28.out.mem = [] := by decide +kernel
theorem q28_regs : q28.out.reg .rsp = some (.ptr 0 8) ∧ q28.out.reg .r14 = some (.reg .rbx) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], q28.out.reg r = some (.reg r) := by decide +kernel

theorem q29_exit : q29.exit = .call "free" := by decide +kernel
theorem q29_mem : q29.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q29_regs : q29.out.reg .rsp = some (.ptr 0 0) ∧ q29.out.reg .rdi = some (.reg .r15) := by
  decide +kernel
theorem q29_keeps : keeps bS q29.out = true := by decide +kernel

theorem q30_exit : q30.exit = .jump label_22 := by decide +kernel
theorem q30_mem : q30.out.mem = [] := by decide +kernel
theorem q30_regs : ∀ r ∈ pRegs, q30.out.reg r = nS.reg r := by decide +kernel

/-! ## The end -/

theorem q31_exit : q31.exit = .cond (cz 1 152) label_24 := by decide +kernel
theorem q31_mem : q31.out.mem = [] := by decide +kernel
theorem q31_rsp : q31.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem q32_exit : q32.exit = .jump "free" := by decide +kernel
theorem q32_mem : q32.out.mem = [] := by decide +kernel
theorem q32_regs : q32.out.reg .rsp = some (.ptr 0 ((pF.P + 8 + 0 : Nat) : Int)) ∧
    q32.out.reg .rdi = some (.reg .r14) ∧ ∀ x ∈ pF.saved, q32.out.reg x.1 = some (.load 0 x.2 8) := by
  decide +kernel

theorem q33_exit : q33.exit = .ret (.load 0 (pF.P + 8) 8) := by decide +kernel
theorem q33_mem : q33.out.mem = [] := by decide +kernel
theorem q33_regs : q33.out.reg .rsp = some (.ptr 0 ((pF.P + 8 + 8 : Nat) : Int)) ∧
    ∀ x ∈ pF.saved, q33.out.reg x.1 = some (.load 0 x.2 8) := by decide +kernel

/-! ## The labels' blocks -/

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b7Offset := by decide +kernel
theorem label_6_eq : label_6Offset = b6Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b10Offset := by decide +kernel
theorem label_9_eq : label_9Offset = b12Offset := by decide +kernel
theorem label_11_eq : label_11Offset = b14Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b16Offset := by decide +kernel
theorem label_15_eq : label_15Offset = b20Offset := by decide +kernel
theorem label_17_eq : label_17Offset = b24Offset := by decide +kernel
theorem label_19_eq : label_19Offset = b23Offset := by decide +kernel
theorem label_20_eq : label_20Offset = b28Offset := by decide +kernel
theorem label_22_eq : label_22Offset = b19Offset := by decide +kernel
theorem label_23_eq : label_23Offset = b31Offset := by decide +kernel
theorem label_24_eq : label_24Offset = b33Offset := by decide +kernel

end

end ProverX64V3Clmul.Shim.Drop.Prog
