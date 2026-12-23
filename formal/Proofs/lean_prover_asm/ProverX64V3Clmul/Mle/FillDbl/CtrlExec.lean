module

public import ProverX64V3Clmul.Mle.FillDbl.TailExec
public meta import ProverX64V3Clmul.Mle.FillDbl.TailExec

/-!
# `fill_eq_doubling`'s scalar blocks, run by the symbolic executor (x86-64)

- `wEntry` from the entry (directive 0): the six pushes and the frame of 104 bytes (region 0, the
  return address at its offset 152), `out[0] = ONE` (region 1, the 16 bytes of `.Lanon….51` at
  region 2, then a zero qword), `G_SPILL_256` to YMM1 (`.LCPI758_0`, region 3, 32-aligned); with
  `r` empty, the epilogue and `ret`, else the level loop's head (`.LBB758_3`, directive 27) with
  RAX the end of `r`, R10 the level `0`, R11 `2`, RBX `1` and R8 `maskR8`;
- `wHead` from the head of level `i` (R10), `r_i` at RDI (region 1, read-only): the bounds checks
  (`2 << i ≤ out.len`, `i ≠ 63`; their failures end stuck at the panics' calls, directives 349 and
  355), `r_i`'s limbs spilled to the frame and to R15, R12, `half = 1 << i` to R14, then the block
  loop (`.LBB758_7`, directive 64) with `rk`'s packed limbs in YMM5 to YMM10, R13 `half / 4`, R9
  `out + 64` and RBP `24 half`, or, with `half < 4`, the tail (directive 160);
- `wSkip` from the tail with no entry left (`half % 4 = 0`): on to `.LBB758_2` (directive 22);
- `wNext` from `.LBB758_2`: the next level's head, or, past `r`'s end, the epilogue and `ret`.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearFillEqDoubling

@[expose] public section

/-- `.Lanon.94652743c5a109e45c8ff487e7f2c5e1.51`: `ONE`'s low 16 bytes. -/
def oneConst : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- `.LCPI758_0`: `G_SPILL_256`. -/
def spill32 : Label := ".LCPI758_0"

/-- At the entry: region 0 the frame, region 1 `out[0]`, regions 2 and 3 the constants. -/
def entryS : SState :=
  { init [160, 24, 16, 32] [(.rsp, .ptr 0 152), (.rdx, .ptr 1 0)] [(oneConst, 2), (spill32, 3)]
      [alignFact 3 32] with roRegions := [2, 3] }

/-- At the head: region 0 the frame, region 1 `r_i`, YMM1 the table. -/
def headS : SState :=
  ({ init [160, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] with roRegions := [1] } : SState).setVReg
    .mm1 spill4

/-- At the tail with no entry left: YMM1 the table. -/
def skipS : SState := (init []).setVReg .mm1 spill4

/-- At `.LBB758_2`: region 0 the frame, YMM1 the table. -/
def nextS : SState := (init [160] [(.rsp, .ptr 0 0)]).setVReg .mm1 spill4

/-- The callee-saved registers, pushed and popped. -/
def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `half = 1 << i` and `2 half`. -/
def halfS : Sym := .bin .shl .W64 (.reg .rbx) (.reg .r10)
def twoHalfS : Sym := .bin .shl .W64 (.reg .r11) (.reg .r10)

/-- The block count `min (half / 4) ((2 half - half) / 4)`, as `cmovae` leaves it. -/
def blocksS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.bin .sub .W64 twoHalfS halfS) (.lit 2))
      (.bin .shr .W64 halfS (.lit 2))))
    (.bin .shr .W64 halfS (.lit 2)) (.bin .shr .W64 (.bin .sub .W64 twoHalfS halfS) (.lit 2))

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [27] 0 entryS
sym_walk wHead := run code (jumpTable code) [64, 160] 27 headS
sym_walk wSkip := run code (jumpTable code) [22] 160 skipS
sym_walk wNext := run code (jumpTable code) [27] 22 nextS

@[expose] public section

/-- The entry's writes: `out[0] = ONE`, then the pushes. -/
def entryWrites : List Write :=
  [⟨1, 16, 8, .lit 0⟩, ⟨1, 8, 8, .load 2 8 8⟩, ⟨1, 0, 8, .load 2 0 8⟩, ⟨0, 104, 8, .reg .rbx⟩,
    ⟨0, 112, 8, .reg .r12⟩, ⟨0, 120, 8, .reg .r13⟩, ⟨0, 128, 8, .reg .r14⟩,
    ⟨0, 136, 8, .reg .r15⟩, ⟨0, 144, 8, .reg .rbp⟩]

/-- RAX at the head: `r`'s end, `RDI + 24 RSI`. -/
def endS : Sym :=
  .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.bin .add .W64 (.reg .rsi)
    (.bin .mul .W64 (.reg .rsi) (.lit 2))) (.lit 8))

/-- The head's spills of `r_i`'s limbs, one qword each in 32 bytes. -/
def headWrites : List Write :=
  [⟨0, 56, 8, .lit 0⟩, ⟨0, 48, 8, .lit 0⟩, ⟨0, 40, 8, .lit 0⟩, ⟨0, 32, 8, .load 1 16 8⟩,
    ⟨0, 88, 8, .lit 0⟩, ⟨0, 80, 8, .lit 0⟩, ⟨0, 72, 8, .lit 0⟩, ⟨0, 64, 8, .load 1 0 8⟩,
    ⟨0, 24, 8, .lit 0⟩, ⟨0, 16, 8, .lit 0⟩, ⟨0, 8, 8, .lit 0⟩, ⟨0, 0, 8, .load 1 8 8⟩]

/-- RBP at the block loop: `24 half`. -/
def rbpS : Sym :=
  .bin .add .W64 (.bin .mul .W64 halfS (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 halfS (.lit 8))
    (.lit 2))

/-- A limb packed in lanes `0` and `2`. -/
def packS (x : Sym) : List Sym := [x, .lit 0, x, .lit 0]

end

public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)

theorem entryRet : wEntry.S0.mem = entryWrites ∧ wEntry.S0.reg .rsp = some (.ptr 0 160) ∧
    keepsAll wEntry.S0 savedRegs = true := by
  decide +kernel

theorem entryHead : wEntry.S1.mem = entryWrites ∧ wEntry.S1.reg .rsp = some (.ptr 0 0) ∧
    wEntry.S1.reg .rdx = some (.ptr 1 0) ∧ wEntry.S1.reg .rbx = some (.lit 1) ∧
    wEntry.S1.reg .r8 = some (.lit maskR8) ∧ wEntry.S1.reg .r10 = some (.lit 0) ∧
    wEntry.S1.reg .r11 = some (.lit 2) ∧ wEntry.S1.reg .rax = some endS ∧
    keepsAll wEntry.S1 [.rcx, .rsi, .rdi] = true ∧
    wEntry.S1.vreg .mm1 = some [.load 3 0 8, .load 3 8 8, .load 3 16 8, .load 3 24 8] := by
  decide +kernel

theorem headTail : wHead.S2.mem = headWrites ∧ wHead.S2.reg .rsp = some (.ptr 0 0) ∧
    wHead.S2.reg .rdi = some (.ptr 1 0) ∧ wHead.S2.reg .r14 = some halfS ∧
    wHead.S2.reg .rsi = some (.bin .sub .W64 twoHalfS halfS) ∧
    wHead.S2.reg .r15 = some (.load 1 0 8) ∧ wHead.S2.reg .r12 = some (.load 1 8 8) ∧
    keepsAll wHead.S2 [.rax, .rbx, .rcx, .rdx, .r8, .r10, .r11] = true ∧
    wHead.S2.vreg .mm1 = some spill4 := by
  decide +kernel

theorem headBlock : wHead.S3.mem = headWrites ∧ wHead.S3.reg .rsp = some (.ptr 0 0) ∧
    wHead.S3.reg .rdi = some (.ptr 1 0) ∧ wHead.S3.reg .r14 = some halfS ∧
    wHead.S3.reg .rsi = some (.bin .sub .W64 twoHalfS halfS) ∧
    wHead.S3.reg .r15 = some (.load 1 0 8) ∧ wHead.S3.reg .r12 = some (.load 1 8 8) ∧
    wHead.S3.reg .r13 = some blocksS ∧ wHead.S3.reg .r9 = some (.bin .add .W64 (.reg .rdx) (.lit 64)) ∧
    wHead.S3.reg .rbp = some rbpS ∧
    keepsAll wHead.S3 [.rax, .rbx, .rcx, .rdx, .r8, .r10, .r11] = true ∧
    wHead.S3.vreg .mm1 = some spill4 ∧
    wHead.S3.vreg .mm5 = some (packS (.load 1 0 8)) ∧
    wHead.S3.vreg .mm6 = some (packS (.load 1 8 8)) ∧
    wHead.S3.vreg .mm7 = some (packS (.load 1 16 8)) ∧
    wHead.S3.vreg .mm8 = some (packS (.bin .xor .W64 (.load 1 8 8) (.load 1 0 8))) ∧
    wHead.S3.vreg .mm9 = some (packS (.bin .xor .W64 (.load 1 16 8) (.load 1 0 8))) ∧
    wHead.S3.vreg .mm10 = some (packS (.bin .xor .W64 (.load 1 16 8) (.load 1 8 8))) := by
  decide +kernel

theorem headWrites_find : ∀ t < 8, findWrite 0 t headWrites = some (.load 1 8 8, t) ∧
    findWrite 0 (32 + t) headWrites = some (.load 1 16 8, t) ∧
    findWrite 0 (64 + t) headWrites = some (.load 1 0 8, t) := by
  decide

theorem headWrites_in : ∀ w ∈ headWrites, w.r = 0 ∧ w.off + w.n ≤ 96 := by decide

theorem skipOut : wSkip.S0.mem = [] ∧
    keepsAll wSkip.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .rsp, .r8, .r10, .r11] = true ∧
    wSkip.S0.vreg .mm1 = some spill4 := by
  decide +kernel

theorem nextRet : wNext.S0.mem = [] ∧ wNext.S0.reg .rsp = some (.ptr 0 160) ∧
    wNext.S0.reg .rbx = some (.load 0 104 8) ∧ wNext.S0.reg .r12 = some (.load 0 112 8) ∧
    wNext.S0.reg .r13 = some (.load 0 120 8) ∧ wNext.S0.reg .r14 = some (.load 0 128 8) ∧
    wNext.S0.reg .r15 = some (.load 0 136 8) ∧ wNext.S0.reg .rbp = some (.load 0 144 8) := by
  decide +kernel

theorem nextHead : wNext.S1.mem = [] ∧ wNext.S1.reg .rsp = some (.ptr 0 0) ∧
    wNext.S1.reg .rdi = some (.bin .add .W64 (.lit 24) (.reg .rdi)) ∧
    wNext.S1.reg .r10 = some (.bin .add .W64 (.reg .r10) (.lit 1)) ∧
    keepsAll wNext.S1 [.rax, .rbx, .rcx, .rdx, .r8, .r11] = true ∧
    wNext.S1.vreg .mm1 = some spill4 := by
  decide +kernel

end

end ProverX64V3Clmul.Mle.FillDbl
