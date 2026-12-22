module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ByteNorm
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ByteNorm
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup64

/-!
# `fold_group::<64>`'s head: the walks (x86-64)

`FoldGroup64.code`. The frame is `5824` bytes below the entry's RSP (`base`): RSP after the prologue
is frame offset `8`, frame offset `0` is `memset`'s return address, the pushes at `5792` to `5824`,
the return address at `5824`, the stack arguments `start` and `out` at `5832` and `5840`.

- `wA64` from the entry (directive 0): the prologue, the columns' zeroing, the slot loop's bound
  `min(8, r9)`, `8` as R9 is the slots' count, to the slot loop's head (146) with R14 `0`. Region 0
  the frame with the return address and the stack arguments, `5848` bytes.
- `wL1` from the slot loop's head (146): slot `r14`'s word index `r11 + slots[r14] · rcx` (region 0
  the slot, at `r8 + 8 r14`), its bounds checks, to the first load (155), or `slice_index_fail`.
- `wL2` from the first load (155): the slot's 64 words (region 2, at `rsi + 8 rax`) turned into its 8
  columns (region 1, the columns' 512 bytes at `rbx - 480`), spilling to frame offsets `24` to `152`
  (region 0, frame offsets `0` to `152`), back to the loop's head (146) or past the loop (267).
- `wM64` from past the loop (267): the `BitFold`'s checks (region 1 its words `32` to `56`, a mismatch
  `assert_failed`), to the call of `memset` through its GOT slot (region 2). Region 0 the frame.
- `wPan16`, `wPan19`, `wPan17`, `wPan18` from the panics' blocks (537, 543, 550, 559): a stop entry's call.
- `wC64` from `memset`'s return (283): the nibble entries' address plus `480`, the mask broadcast
  (region 1 `.LCPI266_1`), to the limb loop's head (286).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The code. -/
abbrev C64 := ProverX64V3Clmul.KeccakGkr.FoldGroup64.code

/-- At the entry: region 0 the frame, RSP at its offset `5824`; R9 the slots' count `8`. -/
def sA64 : SState := init [5848] [(.rsp, .ptr 0 5824), (.r9, .lit 8)]

/-- Slot `r14`'s address, `r8 + 8 r14`. -/
def slotAddr : Sym := .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.reg .r14) (.lit 8))

/-- At the slot loop's head: region 0 slot `r14`. -/
def sL1 : SState := { init [8] [] [] [] [(slotAddr, 0, 0)] with roRegions := [0] }

/-- The slot's words' address at the first load, `rsi + 8 rax`. -/
def wordsAddr : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rax) (.lit 8))

/-- At the first load: region 0 the frame's first `152` bytes (RSP at `8`), region 1 the slot's
columns (RBX at `480`), region 2 the slot's words. -/
def sL2 : SState :=
  { init [152, 512, 512] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 480)] [] [] [(wordsAddr, 2, 0)] with
    roRegions := [2] }

/-- Past the slot loop: the frame (RSP at `8`), the `BitFold`'s words, `memset`'s GOT slot. -/
def sM64 : SState :=
  ({ init [5848, 24, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 (-32))] [] []
      [(.label "memset@GOTPCREL", 2, 0)] with roRegions := [1, 2] }).withKnownBytes
    2 0 8 (.label "memset")

/-- At `memset`'s return: the frame (RSP at `8`), the mask. -/
def sC64 : SState :=
  { init [5848, 1] [(.rsp, .ptr 0 8)] [(".LCPI266_1", 1)] with roRegions := [1] }

end

set_option Elab.async false

sym_walk wA64 := run C64 (jumpTable C64) [146] 0 sA64
sym_walk wL1 := run C64 (jumpTable C64) [155, 537, 543] 146 sL1
sym_walk wL2 := run C64 (jumpTable C64) [146, 267] 155 sL2
sym_walk wM64 := run C64 (jumpTable C64) [550, 559] 267 sM64
sym_walk wC64 := run C64 (jumpTable C64) [286] 283 sC64
sym_walk wPan16 := run C64 (jumpTable C64) [] 537 stackS
sym_walk wPan19 := run C64 (jumpTable C64) [] 543 stackS
sym_walk wPan17 := run C64 (jumpTable C64) [] 550 stackS
sym_walk wPan18 := run C64 (jumpTable C64) [] 559 stackS

@[expose] public section

/-- The slot's word index, `r11 + slots[r14] · rcx`. -/
def idxS64 : Sym := .bin .add .W64 (.reg .r11) (.bin .mul .W64 (.load 0 0 8) (.reg .rcx))

/-- The prologue's pushes: `r15`, `r14`, `r12`, `rbx` below the return address. -/
def pushWrites64 : List (Reg64 × Nat) := [(.r15, 5816), (.r14, 5808), (.r12, 5800), (.rbx, 5792)]

/-- The prologue's writes: the pushes, each the register's atom. -/
abbrev PushesOk64 (S : SState) : Prop :=
  ∀ q ∈ pushWrites64, ∀ j < 8, findWrite 0 (q.2 + j) S.mem = some (.reg q.1, j)

theorem wA64_head : PushesOk64 wA64.S0 ∧ (∀ w ∈ wA64.S0.mem, w.r = 0 ∧ w.off + w.n ≤ 5824) ∧
    wA64.S0.reg .rsp = some (.ptr 0 8) ∧ wA64.S0.reg .rbx = some (.ptr 0 632) ∧
    wA64.S0.reg .r14 = some (.lit 0) ∧ wA64.S0.reg .r10 = some (.lit 8) ∧
    wA64.S0.reg .r11 = some (.load 0 5832 8) ∧
    keeps wA64.S0 [.rdx, .rbp, .rsi, .rdi, .rcx, .r8, .r12, .r13, .r15] = true := by heavy_decide

/-- The registers the slot loop keeps. -/
def loopRegs : List Reg64 := [.rdx, .rbp, .rsi, .rdi, .rcx, .r8, .r12, .r13, .r15]

theorem wL1_stops : keeps wL1.S0 [.rsp] = true ∧ keeps wL1.S1 [.rsp] = true := by heavy_decide

theorem wL1_load : wL1.S1.mem = [] ∧ wL1.S1.reg .rax = some idxS64 ∧
    keeps wL1.S1 ([.rsp, .rbx, .r14, .r10, .r11] ++ loopRegs) = true := by heavy_decide

theorem wL2_next : colsOkAt wL2.S0 1 0 2 = true ∧
    (∀ w ∈ wL2.S0.mem, (w.r = 0 ∧ w.off + w.n ≤ 152) ∨ (w.r = 1 ∧ w.off + w.n ≤ 512)) ∧
    wL2.S0.reg .rsp = some (.ptr 0 8) ∧ wL2.S0.reg .rbx = some (.ptr 1 992) ∧
    wL2.S0.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    keeps wL2.S0 ([.r10, .r11] ++ loopRegs) = true := by heavy_decide

theorem wM64_stops : wM64.S0.reg .rsp = some (.ptr 0 8) ∧ wM64.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem wM64_memset : (∀ w ∈ wM64.S2.mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    wM64.S2.reg .rsp = some (.ptr 0 0) ∧ wM64.S2.reg .rdi = some (.ptr 0 4256) ∧
    wM64.S2.reg .rdx = some (.lit 1536) ∧ wM64.S2.reg .rsi = some (.lit 0) ∧
    wM64.S2.reg .rbx = some (.load 0 5840 8) ∧ wM64.S2.reg .r14 = some (.load 1 0 8) ∧
    wM64.S2.reg .r12 = some (.lit 0) ∧ wM64.S2.reg .r15 = some (.ptr 0 184) ∧
    keeps wM64.S2 [.rbp, .r13] = true := by heavy_decide

theorem wC64_head : wC64.S0.mem = [] ∧ wC64.S0.reg .rsp = some (.ptr 0 8) ∧
    wC64.S0.reg .r14 = some (.bin .add .W64 (.lit 480) (.reg .r14)) ∧
    keeps wC64.S0 [.rbx, .rbp, .r12, .r13, .r15] = true ∧ wC64.S0.vreg .mm0 = some maskLanes := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
