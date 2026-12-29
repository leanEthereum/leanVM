module

public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Fill
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Execute.FinishClosure2Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.FinishClosure2Closure0

/-!
# The count pass's trampoline, run by the symbolic executor (x86-64)

The trampoline of `finish`'s count pass (`FinishClosure2Closure0`), its blocks:
- `b0`, `b1`: the prologue (seven pushes, `stop` over the first), `start ≥ stop` to the epilogue
  (`L22`, `b27`), the environment's word `e` to R8, then the task loop (`L2`, `b4`); run in the
  environment of the frame (region 0, the 56 bytes below RSP and the return address) and the
  environment's word (region 1, at RDI);
- the task's head (`b4`, `b5`, then `b6` or `b9`, then `b10` to `b12`): the view's width, the
  count `P`, the task count `⌈P / w⌉` by a 64- or 32-bit `div` (`step_div`), the chunk's first pc
  `w t` and its length, the `Vec` of the segments' arrays and its length `K`, then the chunk's
  first total's pointer (RAX), its end (RDI), the arrays' offset `t << 14` (R9) and the pc's index
  in the chunk `0` (R10), at the pc loop (`L14`, `b14`);
- a pc (`L14` to `L11`): its total in EBP (`b14`), `K mod 4` segments in the remainder loop
  (`L17`, `b16`), the rest four at a time (`L20`, `b22`), the total written back (`L10`, `b23`),
  the next pc (`L11`, `b24`, `b25`);
- the task loop's end (`L21`, `b3`): the next task, or the epilogue (`b27`).

The head runs in the environment of the words it reads (`headS`): region 0 the closure's two words
at `e`, region 1 the view, regions 2 and 3 the references to the `Vec`, region 4 its buffer and
length, all read-only. A segment's step runs in the environment of the word of `sp` it reads and
the counts it writes (`seg1S`, `seg4S`).
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll noneS)

@[expose] public section

/-- At the entry: region 0 the frame (RSP at its offset 56), region 1 the word at RDI,
read-only. -/
def entryS : SState := initRo [1] [64, 8] [(.rsp, .ptr 0 56), (.rdi, .ptr 1 0)]

/-- At the epilogue: region 0 the frame (RSP at its offset 0). -/
def exitS : SState := init [64] [(.rsp, .ptr 0 0)]

/-- At the loop's end: region 0 the frame's first word, `stop`. -/
def nextS : SState := initRo [0] [8] [(.rsp, .ptr 0 0)]

/-- The prologue's pushes, from the frame's offset 0: `stop` (over RAX), RBX, R12 to R15, RBP. -/
def pushes : List Write :=
  [⟨0, 0, 8, .reg .rdx⟩, ⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r13⟩,
    ⟨0, 32, 8, .reg .r14⟩, ⟨0, 40, 8, .reg .r15⟩, ⟨0, 48, 8, .reg .rbp⟩]

/-- At the task loop's head: region 0 the closure's words `r` and `v` at `e` (R8), region 1 the
view `v`, region 2 the word at `r`, region 3 the word at `cv`, region 4 the `Vec`'s buffer and
length (from `vp + 8`). -/
def headS : SState :=
  initRo [0, 1, 2, 3, 4] [16, 24, 8, 8, 16] [(.r8, .ptr 0 0)] [] []
    [(.load 0 8 8, 1, 0), (.load 0 0 8, 2, 0), (.load 2 0 8, 3, 0), (.load 3 0 8, 4, -8)]

/-- After `div`: RAX and RDX the environment's variables `0` (quotient) and `1` (remainder). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- At a pc: region 0 the `Vec`'s buffer and length (RDX its base), region 1 the pc's total
(RAX). -/
def pcS : SState := initRo [0, 1] [16, 4] [(.rdx, .ptr 0 (-8)), (.rax, .ptr 1 0)]

/-- The address of a segment's count: its array's address (word `o` of region 0) plus
`t << 14` (R9) plus four times the pc's index (R10). -/
def cntAddr (o : Nat) : Sym :=
  mkAdd64 (mkAdd64 (mkAdd64 (.reg .r9) (.load 0 o 8)) (mkBin .mul .W64 (.reg .r10) (.lit 4)))
    (.lit 0)

/-- A step of the remainder loop: region 0 the array's address (RBX), region 1 the count. -/
def seg1S : SState := initRo [0] [8, 4] [(.rbx, .ptr 0 0)] [] [] [(cntAddr 0, 1, 0)]

/-- A step of the unrolled loop: region 0 the four arrays' addresses (RBX), regions 1 to 4 the
counts. -/
def seg4S : SState := initRo [0] [32, 4, 4, 4, 4] [(.rbx, .ptr 0 0)] [] []
  [(cntAddr 0, 1, 0), (cntAddr 8, 2, 0), (cntAddr 16, 3, 0), (cntAddr 24, 4, 0)]

/-- At `L10`: region 0 the pc's total (RAX). -/
def totS : SState := init [4] [(.rax, .ptr 0 0)]

/-- The view's base, width and count, and the `Vec`'s buffer's address and length. -/
def totS0 : Sym := .load 1 0 8
def wS : Sym := .load 1 8 8
def nS : Sym := .load 1 16 8
def spS : Sym := .load 4 0 8
def kS : Sym := .load 4 8 8

/-- The task count `q + 1 - [r = 0]` from the quotient and the remainder. -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk's first pc `w t`, its length `min (P - w t) w`, its first total's pointer and its
end. -/
def offS : Sym := .bin .mul .W64 wS (.reg .rsi)
def lenS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 nS offS) wS)) wS (.bin .sub .W64 nS offS)
def ptrS : Sym := .bin .add .W64 totS0 (.bin .shl .W64 offS (.lit 2))
def endS : Sym := .bin .add .W64 ptrS (.bin .mul .W64 lenS (.lit 4))

/-- `8 K - 8` and `K mod 4` as `b14` computes them, from `K` in R11. -/
def lastS : Sym := .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .r11) (.lit 8))
def remS : Sym :=
  .bin .and .W32 (.bin .add .W32 (.bin .shr .W32 (.un .trunc .W32 lastS) (.lit 3)) (.lit 1)) (.lit 3)

/-- The running total after one, and after four, segments' counts (regions 1 to 4). -/
def sum1S : Sym := .bin .add .W32 (.un .trunc .W32 (.reg .rbp)) (.load 1 0 4)
def sumS (x : Sym) (r : Nat) : Sym := .bin .add .W32 x (.load r 0 4)
def sum4S : Sym := sumS (sumS (sumS (sumS (.reg .rbp) 1) 2) 3) 4

/-- At `b25`: region 0 the `Vec`'s buffer and length (RDX its base). -/
def kS0 : SState := initRo [0] [16] [(.rdx, .ptr 0 (-8))]

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part e1 := exec b1 e0.out
sym_part f3 := exec b3 nextS
sym_part x27 := exec b27 exitS

sym_part h4 := exec b4 headS
sym_part h5 := exec b5 h4.out
sym_part h6a := exec (slice b6 0 2) h5.out
sym_part h6b := exec (slice b6 3 4) (divS h6a.out)
sym_part h7 := exec b7 h6b.out
sym_part h9a := exec (slice b9 0 3) h5.out
sym_part h9b := exec (slice b9 4 4) (divS h9a.out)
sym_part h10a := exec b10 h7.out
sym_part h11a := exec b11 h10a.out
sym_part h12a := exec b12 h11a.out
sym_part h10b := exec b10 h9b.out
sym_part h11b := exec b11 h10b.out
sym_part h12b := exec b12 h11b.out

sym_part p13 := exec b13 noneS
sym_part p14 := exec b14 pcS
sym_part p15 := exec b15 noneS
sym_part p16 := exec b16 seg1S
sym_part p17 := exec b17 noneS
sym_part p18 := exec b18 noneS
sym_part p20 := exec b20 noneS
sym_part p21 := exec b21 noneS
sym_part p22 := exec b22 seg4S
sym_part p23 := exec b23 totS
sym_part p24 := exec b24 noneS
sym_part p25 := exec b25 kS0
sym_part p26 := exec b26 noneS


public section

theorem e0_exit : e0.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))) label_22 := by
  decide +kernel

theorem e1_out : e1.exit = .jump label_2 ∧ e1.out.reg .r8 = some (.load 1 0 8) ∧
    e1.out.reg .rsp = some (.ptr 0 0) ∧
    keepsAll e1.out [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] =
      true ∧ e1.out.mem = pushes := by
  decide +kernel

theorem f3_out : f3.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.load 0 0 8))
      label_22 ∧ f3.out.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧
    f3.out.reg .rsp = some (.ptr 0 0) ∧
    keepsAll f3.out [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
      .r15] = true ∧ f3.out.mem = [] := by
  decide +kernel

theorem x27_out : x27.exit = .ret (.load 0 56 8) ∧ x27.out.reg .rbx = some (.load 0 8 8) ∧
    x27.out.reg .r12 = some (.load 0 16 8) ∧ x27.out.reg .r13 = some (.load 0 24 8) ∧
    x27.out.reg .r14 = some (.load 0 32 8) ∧ x27.out.reg .r15 = some (.load 0 40 8) ∧
    x27.out.reg .rbp = some (.load 0 48 8) ∧ x27.out.reg .rsp = some (.ptr 0 64) ∧
    x27.out.mem = [] := by
  decide +kernel

theorem h4_exit : h4.exit = .cond (.cmp .eq .W64 (.bin .and .W64 wS wS) (.lit 0)) label_23 := by
  decide +kernel

theorem h5_exit :
    h5.exit = .cond (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0))
      label_4 := by decide +kernel

theorem h6a_regs : h6a.exit = .fall ∧ h6a.out.reg .rax = some nS ∧
    h6a.out.reg .rdx = some (.lit 0) ∧ h6a.out.reg .r11 = some wS := by decide +kernel

theorem h6b_exit : h6b.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) cntS)) label_21 := by
  decide +kernel

theorem h7_out : h7.exit = .jump label_7 ∧ h7.out = h6b.out := by decide +kernel

theorem h9a_regs : h9a.exit = .fall ∧ h9a.out.reg .rax = some (.un .trunc .W32 nS) ∧
    h9a.out.reg .rdx = some (.lit 0) ∧ h9a.out.reg .r11 = some wS := by decide +kernel

theorem h9b_exit : h9b.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) cntS)) label_21 := by
  decide +kernel

/-- The head's tail, from either `div`. -/
@[expose] def HeadTail (S10 S11 S12 : SState) (x10 x11 x12 : Exit) : Prop :=
  x10 = .cond (.cmp .eq .W64 nS offS) label_21 ∧
    x11 = .cond (.cmp .eq .W64 (.bin .and .W64 kS kS) (.lit 0)) label_21 ∧
    x12 = .cond (.cmp .eq .W64 (.bin .and .W64 kS kS) (.lit 0)) label_11 ∧
    S10.mem = [] ∧ S11.mem = [] ∧ S12.mem = [] ∧ keepsAll S11 [.rsi, .rsp] = true ∧
    S11.reg .r8 = some (.ptr 0 0) ∧
    S12.reg .rax = some ptrS ∧ S12.reg .rdi = some endS ∧ S12.reg .rdx = some (.load 3 0 8) ∧
    S12.reg .r8 = some (.ptr 0 0) ∧ S12.reg .r9 = some (.bin .shl .W64 (.reg .rsi) (.lit 14)) ∧
    S12.reg .r10 = some (.lit 0) ∧ S12.reg .r11 = some kS ∧
    keepsAll S12 [.rcx, .rsi, .rsp, .rbp, .r12, .r13, .r14, .r15] = true

theorem head_a : HeadTail h10a.out h11a.out h12a.out h10a.exit h11a.exit h12a.exit := by
  unfold HeadTail; decide +kernel

theorem head_b : HeadTail h10b.out h11b.out h12b.out h10b.exit h11b.exit h12b.exit := by
  unfold HeadTail; decide +kernel

theorem p13_out : p13.exit = .fall ∧ p13.out = noneS := by decide +kernel

theorem p14_out : p14.exit = .cond (.cmp .eq .W32 remS (.lit 0)) label_15 ∧
    p14.out.reg .rbp = some (.load 1 0 4) ∧ p14.out.reg .r12 = some remS ∧
    p14.out.reg .r14 = some (.load 0 0 8) ∧ p14.out.reg .r15 = some lastS ∧
    p14.out.reg .rax = some (.ptr 1 0) ∧ p14.out.reg .rdx = some (.ptr 0 (-8)) ∧
    keepsAll p14.out [.rbx, .rcx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11, .r13] = true ∧
    p14.out.mem = [] := by
  decide +kernel

theorem p15_out : p15.exit = .fall ∧
    p15.out.reg .r12 = some (.bin .shl .W32 (.reg .r12) (.lit 3)) ∧
    p15.out.reg .rbx = some (.reg .r14) ∧
    keepsAll p15.out [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r13, .r14,
      .r15] = true ∧ p15.out.mem = [] := by
  decide +kernel

theorem p16_out : p16.exit = .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 18446744073709551608) (.reg .r12)) (.lit 0))) label_17 ∧
    p16.out.reg .rbx = some (.ptr 0 8) ∧ p16.out.reg .rbp = some sum1S ∧
    p16.out.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r12)) ∧
    keepsAll p16.out [.rax, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11, .r14, .r15] = true ∧
    p16.out.mem = [⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] := by
  decide +kernel

theorem p17_out : p17.exit = .cond (.not (.cmp .ult .W64 (.reg .r15) (.lit 24))) label_19 ∧
    keepsAll p17.out allRegs = true ∧ p17.out.mem = [] := by
  decide +kernel

theorem p18_out : p18.exit = .jump label_10 ∧ p18.out = noneS := by decide +kernel

theorem p20_out : p20.exit = .cond (.cmp .ult .W64 (.reg .r15) (.lit 24)) label_10 ∧
    p20.out.reg .rbx = some (.reg .r14) ∧
    keepsAll p20.out [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
      .r14, .r15] = true ∧ p20.out.mem = [] := by
  decide +kernel

theorem p21_out : p21.exit = .fall ∧
    p21.out.reg .r11 = some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r11) (.lit 8))) ∧
    keepsAll p21.out [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r12, .r13,
      .r14, .r15] = true ∧ p21.out.mem = [] := by
  decide +kernel

theorem p22_out : p22.exit = .cond (.not (.cmp .eq .W64 (.ptr 0 32) (.reg .r11))) label_20 ∧
    p22.out.reg .rbx = some (.ptr 0 32) ∧ p22.out.reg .rbp = some sum4S ∧
    keepsAll p22.out [.rax, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] = true ∧
    p22.out.mem = [⟨4, 0, 4, sumS (sumS (sumS (.reg .rbp) 1) 2) 3⟩,
      ⟨3, 0, 4, sumS (sumS (.reg .rbp) 1) 2⟩, ⟨2, 0, 4, sumS (.reg .rbp) 1⟩,
      ⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] := by
  decide +kernel

theorem p23_out : p23.exit = .fall ∧ p23.out.reg .rax = some (.ptr 0 0) ∧
    keepsAll p23.out [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
      .r14, .r15] = true ∧ p23.out.mem = [⟨0, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] := by
  decide +kernel

theorem p24_out : p24.exit = .cond (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rax)) (.reg .rdi))
      label_21 ∧ p24.out.reg .rax = some (.bin .add .W64 (.lit 4) (.reg .rax)) ∧
    keepsAll p24.out [.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
      .r14, .r15] = true ∧ p24.out.mem = [] := by
  decide +kernel

theorem p25_out : p25.exit = .cond (.not (.cmp .eq .W64 (.bin .and .W64 (.load 0 8 8)
      (.load 0 8 8)) (.lit 0))) label_14 ∧
    p25.out.reg .r10 = some (.bin .add .W64 (.reg .r10) (.lit 1)) ∧
    p25.out.reg .r11 = some (.load 0 8 8) ∧ p25.out.reg .rdx = some (.ptr 0 (-8)) ∧
    keepsAll p25.out [.rax, .rbx, .rcx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r12, .r13, .r14,
      .r15] = true ∧ p25.out.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Pool.FinishCounts
