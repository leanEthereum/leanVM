module

public import ProverX64V3Clmul.Pool.FinishCall.CntCode
public import ProverX64V3Clmul.Pool.FinishCall.FixWalks
public meta import ProverX64V3Clmul.Pool.FinishCall.CntCode
public meta import ProverX64V3Clmul.Pool.FinishCall.FixWalks

/-!
# The count pass's inline scan in `segments::run`, run by the symbolic executor (x86-64)

With fewer than `4097` pcs or one thread, `run` scans the counts itself (`L662` to `L682`), the
trampoline's loops inlined. The walks, at the directives of `code`:

- `sI` (`L662`, `4070`): no pc, to `L731` (`4567`); else task `0` at `L665` (`4080`);
- `sT` (`L665`, `4080`): the task's head, the view's width (a zero width panics, `L837`), the
  count's `div` by it (64- or 32-bit, a stuck leaf at the `div`); `sT64`, `sT32` go on after it:
  past the tasks, an empty chunk or no segment, to the next task (`L664`, `4076`); else the chunk's
  first pc at `L673` (`4131`);
- `sN` (`L664`, `4076`): the next task, or `L731`;
- `sP` (`L673`, `4131`): a pc's total in EBP, then `K mod 4` segments in the remainder loop (`L675`,
  `4143`, `sR`), four at a time (`L679`, `4160`, `sU`), the total written back (`L680`, `4184`,
  `sW`), the next pc (`L682`, `4126`, `sX`).

The task's head runs in `run`'s frame (region 0), where the environment's chain is (`L636`): its
words are aliases, RSI the closure's address `R + 448`. A pc runs with RCX the `Vec`'s address
`R + 528` in the frame and RAX the pc's total (region 1); a segment's step in the environment of
the `sp` words it reads (region 0) and the counts it writes (`scanCnt`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (keepsAll)
open ProverX64V3Clmul.Pool.FinishCall.Fix (afterDiv)

@[expose] public section

/-- The scan's cuts: `L731` (`4567`), `L664` (`4076`), `L665` (`4080`), `L673` (`4131`), `L675`
(`4143`), `L679` (`4160`), `L680` (`4184`), `L682` (`4126`), and the zero width's panic (`L837`,
`5127`). -/
def scanCuts : List Nat := [4567, 4076, 4080, 4131, 4143, 4160, 4184, 4126, 5127]

/-- The frame (RSP at its offset 8). -/
def scanFr : SState := initRo [] [2456] [(.rsp, .ptr 0 8)]

/-- The task's head: RSI the closure's address `R + 448` (frame offset `456`); the chain's words
as aliases: at `456` the view `R + 1024`, at `448` the reference `R + 672`, at `672` the reference
`R + 664`, at `664` the `Vec`'s address `R + 528`. -/
def scanT : SState := initRo [] [2456] [(.rsp, .ptr 0 8), (.rsi, .ptr 0 456)] [] []
  [(.load 0 464 8, 0, 1032), (.load 0 456 8, 0, 680), (.load 0 680 8, 0, 672), (.load 0 672 8, 0, 536)]

/-- A pc: the frame read-only, RCX the `Vec`'s address, RAX the pc's total (region 1). -/
def scanP : SState := initRo [0] [2456, 4] [(.rsp, .ptr 0 8), (.rcx, .ptr 0 536), (.rax, .ptr 1 0)]

/-- The address of a segment's count: its array's address (word `o` of region 0) plus `t << 14`
(R8) plus four times the pc's index in the chunk (R9). -/
def scanCnt (o : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .r8) (.load 0 o 8)) (.bin .mul .W64 (.reg .r9) (.lit 4))

/-- A step of the remainder loop: region 0 the array's address (R11), region 1 the count. -/
def scanR : SState := initRo [0] [8, 4] [(.r11, .ptr 0 0)] [] [] [(scanCnt 0, 1, 0)]

/-- A step of the unrolled loop: region 0 the four arrays' addresses (R11), regions 1 to 4 the
counts. -/
def scanU : SState := initRo [0] [32, 4, 4, 4, 4] [(.r11, .ptr 0 0)] [] []
  [(scanCnt 0, 1, 0), (scanCnt 8, 2, 0), (scanCnt 16, 3, 0), (scanCnt 24, 4, 0)]

/-- The total written back: region 0 the pc's total (RAX). -/
def scanW : SState := init [4] [(.rax, .ptr 0 0)]

/-- The next pc: the frame read-only, RCX the `Vec`'s address. -/
def scanX : SState := initRo [0] [2456] [(.rsp, .ptr 0 8), (.rcx, .ptr 0 536)]

end

set_option Elab.async false

sym_walk sI := run code cjt scanCuts 4070 scanFr
sym_walk sT := run code cjt scanCuts 4080 scanT
sym_walk sT64 := run code cjt scanCuts 4094 (afterDiv sT.S2)
sym_walk sT32 := run code cjt scanCuts 4099 (afterDiv sT.S1)
sym_walk sN := run code cjt scanCuts 4076 scanFr
sym_walk sP := run code cjt scanCuts 4131 scanP
sym_walk sR := run code cjt scanCuts 4143 scanR
sym_walk sU := run code cjt scanCuts 4160 scanU
sym_walk sW := run code cjt scanCuts 4184 scanW
sym_walk sX := run code cjt scanCuts 4126 scanX

@[expose] public section

/-! ## A pc -/

/-- `8 K - 8`, `K` in R10. -/
def lastK : Sym := .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .r10) (.lit 8))

/-- `K mod 4` as `L673` computes it. -/
def remK : Sym :=
  .bin .and .W32 (.bin .add .W32 (.bin .shr .W32 (.un .trunc .W32 lastK) (.lit 3)) (.lit 1)) (.lit 3)

/-- No remainder. -/
def cRem0 : SBool := .cmp .eq .W32 remK (.lit 0)

/-- Fewer than four segments. -/
def cLt4 : SBool := .cmp .ult .W64 lastK (.lit 24)

theorem sP_eq : run code cjt scanCuts 4131 scanP = some
    [⟨[(cLt4, true), (cRem0, true)], sP.S0, .at 4184⟩, ⟨[(cLt4, false), (cRem0, true)], sP.S1, .at 4160⟩,
     ⟨[(cRem0, false)], sP.S2, .at 4143⟩] := by
  rw [sP]; rfl

/-- The registers a pc's pass keeps. -/
def scanKeep : List Reg64 := [.rdx, .rsi, .rdi, .r8, .r9]

/-- At `L675`, `L679` or `L680`: RAX the total's address, EBP the total, R11 and R14 `sp`, R15
`8 K - 8`; R12 `8 (K mod 4)` at `L675`, R10 `sp + 8 K` at `L679`. -/
theorem sP_S : (sP.S0.reg .rax = some (.ptr 1 0) ∧ sP.S0.reg .rcx = some (.ptr 0 536) ∧
      sP.S0.reg .rbp = some (.load 1 0 4) ∧ sP.S0.reg .r15 = some lastK ∧ sP.S0.mem = [] ∧
      keepsAll sP.S0 (.r10 :: scanKeep) = true) ∧
    (sP.S1.reg .rax = some (.ptr 1 0) ∧ sP.S1.reg .rcx = some (.ptr 0 536) ∧
      sP.S1.reg .rbp = some (.load 1 0 4) ∧ sP.S1.reg .r11 = some (.load 0 544 8) ∧
      sP.S1.reg .r10 = some (.bin .add .W64 (.load 0 544 8) (.bin .mul .W64 (.reg .r10) (.lit 8))) ∧
      sP.S1.mem = [] ∧ keepsAll sP.S1 scanKeep = true) ∧
    (sP.S2.reg .rax = some (.ptr 1 0) ∧ sP.S2.reg .rcx = some (.ptr 0 536) ∧
      sP.S2.reg .rbp = some (.load 1 0 4) ∧ sP.S2.reg .r11 = some (.load 0 544 8) ∧
      sP.S2.reg .r14 = some (.load 0 544 8) ∧ sP.S2.reg .r15 = some lastK ∧
      sP.S2.reg .r12 = some (.bin .shl .W32 remK (.lit 3)) ∧ sP.S2.mem = [] ∧
      keepsAll sP.S2 (.r10 :: scanKeep) = true) := by
  decide +kernel

/-- RSP kept by a pc's head. -/
theorem sP_rsp : sP.S1.reg .rsp = some (.ptr 0 8) ∧ sP.S2.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## A segment's step -/

/-- The remainder loop's end. -/
def cR0 : SBool := (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.reg .r12)) (.lit 0)).not

/-- Fewer than four segments, from R15. -/
def cR24 : SBool := .cmp .ult .W64 (.reg .r15) (.lit 24)

theorem sR_eq : run code cjt scanCuts 4143 scanR = some
    [⟨[(cR0, true)], sR.S0, .at 4143⟩, ⟨[(cR24, true), (cR0, false)], sR.S1, .at 4184⟩,
     ⟨[(cR24, false), (cR0, false)], sR.S2, .at 4160⟩] := by
  rw [sR]; rfl

/-- The registers a segment's step keeps. -/
def segKeep : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r14, .r15]

/-- The registers the unrolled loop's step keeps. -/
def segKeepU : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9, .r15]

/-- The count written with the running total, the total grown by the count, R11 to the next
array's address, R12 down by `8`; at `L679`, R10 `sp + 8 K`. -/
theorem sR_S : (sR.S0.reg .rbp = some (.bin .add .W32 (.un .trunc .W32 (.reg .rbp)) (.load 1 0 4)) ∧
      sR.S0.reg .r11 = some (.ptr 0 8) ∧
      sR.S0.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r12)) ∧
      sR.S0.mem = [⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] ∧ keepsAll sR.S0 (.r10 :: segKeep) = true) ∧
    (sR.S1.reg .rbp = some (.bin .add .W32 (.un .trunc .W32 (.reg .rbp)) (.load 1 0 4)) ∧
      sR.S1.mem = [⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] ∧ keepsAll sR.S1 (.r10 :: segKeep) = true) ∧
    (sR.S2.reg .rbp = some (.bin .add .W32 (.un .trunc .W32 (.reg .rbp)) (.load 1 0 4)) ∧
      sR.S2.reg .r11 = some (.ptr 0 8) ∧
      sR.S2.reg .r10 = some (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r10) (.lit 8))) ∧
      sR.S2.mem = [⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] ∧ keepsAll sR.S2 segKeep = true) := by
  decide +kernel

/-- The unrolled loop's end. -/
def cU : SBool := (SBool.cmp .eq .W64 (.ptr 0 32) (.reg .r10)).not

/-- The running total after `m` of four counts (regions `1` to `4`), from EBP. -/
def sumU : Nat → Sym
  | 0 => .reg .rbp
  | m + 1 => .bin .add .W32 (sumU m) (.load (m + 1) 0 4)

theorem sU_eq : run code cjt scanCuts 4160 scanU = some
    [⟨[(cU, true)], sU.S0, .at 4160⟩, ⟨[(cU, false)], sU.S0, .at 4184⟩] := by
  rw [sU]; rfl

/-- Four counts written with the running totals, the total grown by the four, R11 by `32`. -/
theorem sU_S : sU.S0.reg .rbp = some (sumU 4) ∧ sU.S0.reg .r11 = some (.ptr 0 32) ∧
    sU.S0.mem = [⟨4, 0, 4, sumU 3⟩, ⟨3, 0, 4, sumU 2⟩, ⟨2, 0, 4, sumU 1⟩,
      ⟨1, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] ∧
    keepsAll sU.S0 (.r10 :: .r12 :: segKeepU) = true := by
  decide +kernel

/-! ## The total and the next pc -/

/-- Past the chunk's last total. -/
def cW : SBool := (SBool.cmp .eq .W64 (.ptr 0 4) (.reg .rdx)).not

theorem sW_eq : run code cjt scanCuts 4184 scanW = some
    [⟨[(cW, true)], sW.S0, .at 4126⟩, ⟨[(cW, false)], sW.S0, .at 4076⟩] := by
  rw [sW]; rfl

theorem sW_S : sW.S0.reg .rax = some (.ptr 0 4) ∧ sW.S0.mem = [⟨0, 0, 4, .un .trunc .W32 (.reg .rbp)⟩] ∧
    keepsAll sW.S0 [.rcx, .rdx, .rsi, .rdi, .rsp, .r8, .r9] = true := by
  decide +kernel

/-- No segment, `K` from the `Vec`. -/
def cK0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 552 8) (.load 0 552 8)) (.lit 0)

/-- Past the chunk's last total, from RAX. -/
def cX : SBool := (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rax)) (.reg .rdx)).not

theorem sX_eq : run code cjt scanCuts 4126 scanX = some
    [⟨[(cX, true), (cK0, true)], sX.S0, .at 4126⟩, ⟨[(cX, false), (cK0, true)], sX.S0, .at 4076⟩,
     ⟨[(cK0, false)], sX.S1, .at 4131⟩] := by
  rw [sX]; rfl

/-- The next pc: R9 up by one, R10 `K`. -/
theorem sX_S : sX.S1.reg .r9 = some (.bin .add .W64 (.reg .r9) (.lit 1)) ∧
    sX.S1.reg .r10 = some (.load 0 552 8) ∧ sX.S1.mem = [] ∧ sX.S1.reg .rcx = some (.ptr 0 536) ∧
    sX.S1.reg .rsp = some (.ptr 0 8) ∧
    keepsAll sX.S1 [.rax, .rdx, .rsi, .rdi, .r8] = true := by
  decide +kernel

end

@[expose] public section

/-! ## The scan's entry and the task loop -/

/-- No pc (R14 the count). -/
def cP0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)

theorem sI_eq : run code cjt scanCuts 4070 scanFr = some
    [⟨[(cP0, true)], sI.S0, .at 4567⟩, ⟨[(cP0, false)], sI.S1, .at 4080⟩] := by
  rw [sI]; rfl

/-- At `L731`, RAX `IN_TASK`'s address (the frame's word at `64`); at task `0`, RSI the closure's
address (the frame's word at `704`), RDI `0`. -/
theorem sI_S : sI.S0.reg .rsp = some (.ptr 0 8) ∧ sI.S0.reg .rax = some (.load 0 72 8) ∧ sI.S0.mem = [] ∧
    sI.S1.reg .rsp = some (.ptr 0 8) ∧ sI.S1.reg .rsi = some (.load 0 712 8) ∧
    sI.S1.reg .rdi = some (.lit 0) ∧ sI.S1.mem = [] := by
  decide +kernel

/-- Past the last task (the task count the frame's word at `80`). -/
def cLast : SBool := .cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.load 0 88 8)

theorem sN_eq : run code cjt scanCuts 4076 scanFr = some
    [⟨[(cLast, true)], sN.S0, .at 4567⟩, ⟨[(cLast, false)], sN.S1, .at 4080⟩] := by
  rw [sN]; rfl

theorem sN_S : sN.S0.reg .rsp = some (.ptr 0 8) ∧ sN.S0.reg .rax = some (.load 0 72 8) ∧ sN.S0.mem = [] ∧
    sN.S1.reg .rsp = some (.ptr 0 8) ∧ sN.S1.reg .rdi = some (.bin .add .W64 (.reg .rdi) (.lit 1)) ∧
    sN.S1.mem = [] ∧ keepsAll sN.S1 [.rsi] = true := by
  decide +kernel

/-! ## A task's head -/

/-- The view's width (the frame's word at `1032`), its count (at `1040`). -/
def cWid0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 1040 8) (.load 0 1040 8)) (.lit 0)

/-- The count and the width below `2 ^ 32`. -/
def cSm : SBool :=
  .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 0 1048 8) (.load 0 1040 8)) (.lit 32)) (.lit 0)

theorem sT_eq : run code cjt scanCuts 4080 scanT = some
    [⟨[(cWid0, true)], sT.S0, .at 5127⟩, ⟨[(cSm, true), (cWid0, false)], sT.S1, .stuck 4098⟩,
     ⟨[(cSm, false), (cWid0, false)], sT.S2, .stuck 4093⟩] := by
  rw [sT]; rfl

/-- At the `div`s: RAX the count (its low half for the 32-bit `div`), RDX `0`, R10 the width. -/
theorem sT_S : sT.S1.reg .rax = some (.un .trunc .W32 (.load 0 1048 8)) ∧ sT.S1.reg .rdx = some (.lit 0) ∧
    sT.S1.reg .r10 = some (.load 0 1040 8) ∧
    sT.S2.reg .rax = some (.load 0 1048 8) ∧ sT.S2.reg .rdx = some (.lit 0) ∧
    sT.S2.reg .r10 = some (.load 0 1040 8) := by
  decide +kernel

theorem sT_div : Execute.SegmentsRun.code[4098]? = some (divDir .W32 .r10) ∧
    Execute.SegmentsRun.code[4093]? = some (divDir .W64 .r10) := by
  decide +kernel

/-- The task count `q + 1 - [r = 0]`. -/
def nTS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- Task `t`'s first pc `4096 t`, its chunk's length, its first total's address and its end. -/
def offT : Sym := .bin .mul .W64 (.load 0 1040 8) (.reg .rdi)
def lenT : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 0 1048 8) offT) (.load 0 1040 8))) (.load 0 1040 8)
    (.bin .sub .W64 (.load 0 1048 8) offT)
def ptrT : Sym := .bin .add .W64 (.load 0 1032 8) (.bin .shl .W64 offT (.lit 2))
def endT : Sym := .bin .add .W64 ptrT (.bin .mul .W64 lenT (.lit 4))

/-- Past the tasks; an empty chunk; a chunk of one pc. -/
def cPast : SBool := .not (.cmp .ult .W64 (.reg .rdi) nTS)
def cEmptyT : SBool := .cmp .eq .W64 (.load 0 1048 8) offT
def cOne : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) ptrT) endT)

/-- Either `div`'s walk on to the chunk's first pc. -/
def TaskWalk (W : Option (List Leaf)) (S0 S1 S2 S3 S4 : SState) : Prop :=
  W = some
    [⟨[(cPast, true)], S0, .at 4076⟩, ⟨[(cEmptyT, true), (cPast, false)], S1, .at 4076⟩,
     ⟨[(cK0, true), (cEmptyT, false), (cPast, false)], S2, .at 4076⟩,
     ⟨[(cK0.not, true), (cK0, false), (cEmptyT, false), (cPast, false)], S3, .at 4131⟩,
     ⟨[(cOne, true), (cK0.not, false), (cK0, false), (cEmptyT, false), (cPast, false)], S4, .at 4126⟩,
     ⟨[(cOne, false), (cK0.not, false), (cK0, false), (cEmptyT, false), (cPast, false)], S4, .at 4076⟩] ∧
  S2.mem = [] ∧ S2.reg .rsp = some (.ptr 0 8) ∧ S2.reg .rsi = some (.ptr 0 456) ∧ keepsAll S2 [.rdi] = true ∧
  S3.mem = [] ∧ S3.reg .rsp = some (.ptr 0 8) ∧ S3.reg .rsi = some (.ptr 0 456) ∧ keepsAll S3 [.rdi] = true ∧
  S3.reg .rax = some ptrT ∧ S3.reg .rdx = some endT ∧ S3.reg .rcx = some (.load 0 672 8) ∧
  S3.reg .r8 = some (.bin .shl .W64 (.reg .rdi) (.lit 14)) ∧ S3.reg .r9 = some (.lit 0) ∧
  S3.reg .r10 = some (.load 0 552 8)

theorem sT64_walk : TaskWalk (run code cjt scanCuts 4094 (afterDiv sT.S2)) sT64.S0 sT64.S1 sT64.S2 sT64.S3
    sT64.S4 := by
  refine ⟨by rw [sT64]; rfl, ?_⟩
  decide +kernel

theorem sT32_walk : TaskWalk (run code cjt scanCuts 4099 (afterDiv sT.S1)) sT32.S0 sT32.S1 sT32.S2 sT32.S3
    sT32.S4 := by
  refine ⟨by rw [sT32]; rfl, ?_⟩
  decide +kernel

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
