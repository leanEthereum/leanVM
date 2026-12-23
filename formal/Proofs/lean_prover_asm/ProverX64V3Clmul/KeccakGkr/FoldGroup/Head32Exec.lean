module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup32

/-!
# `fold_group::<32>`'s head: the walks (x86-64)

`FoldGroup32.code`. The frame's base `B` is `3808` below the entry's RSP: RSP after the prologue is
`B + 8`, `memset`'s return address at `B`.

- `wA` from the entry (directive 0): the prologue, the spills, `out` into RBX, the `memset` of the
  columns (region 0 the frame from `B` with the stack argument, `3824` bytes; region 1 `memset`'s
  GOT slot).
- `wR` from `memset`'s return (20): the length reloaded, RAX the frame's `2192`, to the slot loop's
  head (23).
- `wL1` from the slot loop's head (23), the slot's index in R14: the slot read (region 1, at
  `r12 + 8 r14`) and its bounds checks, to the first load (32), or the panics (416, 421). Region 0
  is the frame's first `200` bytes.
- `wL2` from the first load (32): the slot's 64 words (region 1, at `rbp + 8 rdi`) turned into its
  8 columns below RAX (region 2, from `rax - 480`), to the loop's head (23) for the next slot, or
  past the loop (144) after the fourth.
- `wT` from past the loop (144): the `BitFold`'s checks (region 1 its words, the frame's `16` holding
  its address), the `memset` of the words' buffer (region 2 the GOT slot), or the panics (427, 434).
- `wC` from `memset`'s return (158): R14 to the nibble entries' second half, the mask broadcast
  (region 1 `.LCPI263_1`), RDX the columns' upper half, to the limb loop's head (162).
- `wP15`, `wP18`, `wP16`, `wP17` from the panics' blocks: the call of a stop entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup.H32

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- The code. -/
abbrev C := ProverX64V3Clmul.KeccakGkr.FoldGroup32.code

/-- The slot's entry, `r12 + 8 r14`. -/
def slotA : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r14) (.lit 8))

/-- The slot's words, `rbp + 8 rdi`. -/
def wordsA : Sym := .bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rdi) (.lit 8))

def gotS : Sym := .label "memset@GOTPCREL"

def sA : SState :=
  ({ init [3824, 8] [(.rsp, .ptr 0 3808)] [] [] [(gotS, 1, 0)] with roRegions := [1] }).withKnownBytes
    1 0 8 (.label "memset")

def sR : SState := { init [3824] [(.rsp, .ptr 0 8)] with roRegions := [] }

def sL1 : SState :=
  { init [200, 8] [(.rsp, .ptr 0 8)] [] [] [(slotA, 1, 0)] with roRegions := [1] }

def sL2 : SState :=
  { init [200, 512, 512] [(.rsp, .ptr 0 8), (.rax, .ptr 2 480)] [] [] [(wordsA, 1, 0)] with
    roRegions := [1] }

def sT : SState :=
  (({ init [200, 24, 8] [(.rsp, .ptr 0 8)] [] [] [(gotS, 2, 0)] with
    roRegions := [1, 2] }).withKnownBytes 2 0 8 (.label "memset")).withKnownBytes 0 16 8 (.ptr 1 (-32))

def sC : SState :=
  { init [200, 1] [(.rsp, .ptr 0 8)] [(".LCPI263_1", 1)] with roRegions := [1] }

end

set_option Elab.async false

sym_walk wA := run C (jumpTable C) [] 0 sA
sym_walk wR := run C (jumpTable C) [23] 20 sR
sym_walk wL1 := run C (jumpTable C) [32, 416, 421] 23 sL1
sym_walk wL2 := run C (jumpTable C) [23, 144] 32 sL2
sym_walk wT := run C (jumpTable C) [427, 434] 144 sT
sym_walk wC := run C (jumpTable C) [162] 158 sC
sym_walk wP15 := run C (jumpTable C) [] 416 stackS
sym_walk wP18 := run C (jumpTable C) [] 421 stackS
sym_walk wP16 := run C (jumpTable C) [] 427 stackS
sym_walk wP17 := run C (jumpTable C) [] 434 stackS


@[expose] public section

/-- The prologue's pushes, below the return address at the frame's `3808`, and the spills of RDI
and RDX at the frame's `16`, `24`. -/
def pushWrites : List (Reg64 × Nat) :=
  [(.rbp, 3800), (.r15, 3792), (.r14, 3784), (.r13, 3776), (.r12, 3768), (.rbx, 3760)]

def spillWrites : List (Reg64 × Nat) := [(.rdi, 16), (.rdx, 24)]

/-- The slot's word index, `r15 + slot · r13`. -/
def idxS : Sym := .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.load 1 0 8) (.reg .r13))

/-- The loop's condition: another slot. -/
def nextS : SBool := (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.lit 4)).not

theorem wA_call : wA.S0.reg .rsp = some (.ptr 0 0) ∧ wA.S0.reg .rdi = some (.ptr 0 1712) ∧
    wA.S0.reg .rdx = some (.lit 2048) ∧ wA.S0.reg .rsi = some (.lit 0) ∧
    wA.S0.reg .rbp = some (.reg .rsi) ∧ wA.S0.reg .r12 = some (.reg .r8) ∧
    wA.S0.reg .r13 = some (.reg .rcx) ∧ wA.S0.reg .rbx = some (.load 0 3816 8) ∧
    wA.S0.reg .r14 = some (.lit 0) ∧ wA.S0.reg .r15 = some (.reg .r9) ∧
    (∀ q ∈ pushWrites ++ spillWrites, ∀ j < 8, findWrite 0 (q.2 + j) wA.S0.mem = some (.reg q.1, j)) ∧
    (∀ w ∈ wA.S0.mem, w.r = 0 ∧ (w.off + w.n ≤ 32 ∨ 3760 ≤ w.off ∧ w.off + w.n ≤ 3808)) := by
  heavy_decide

theorem wR_head : wR.S0.mem = [] ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
    wR.S0.reg .rax = some (.ptr 0 2192) ∧ wR.S0.reg .rsi = some (.load 0 24 8) ∧
    keeps wR.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by heavy_decide

/-- A state of `wL1`'s leaves: no writes, RSP the frame's `8`, RDI the slot's word index, the loop's
registers kept. -/
def L1Ok (S : SState) : Prop := S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rdi = some idxS ∧ keeps S [.rax, .rbx, .rsi, .rbp, .r12, .r13, .r14, .r15] = true

theorem wL1_states : L1Ok wL1.S0 ∧ L1Ok wL1.S1 := by
  unfold L1Ok
  heavy_decide

theorem wL2_body : colsOkAt wL2.S0 2 0 1 = true ∧ wL2.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ w ∈ wL2.S0.mem, (w.r = 2 ∧ w.off + w.n ≤ 512) ∨ (w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 200)) ∧
    wL2.S0.reg .rax = some (.ptr 2 992) ∧
    wL2.S0.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    keeps wL2.S0 [.rbx, .rsi, .rbp, .r12, .r13, .r15] = true := by heavy_decide

theorem wT_stops : wT.S0.reg .rsp = some (.ptr 0 8) ∧ wT.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem wT_memset : wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 0 176) ∧
    wT.S2.reg .rdx = some (.lit 1536) ∧ wT.S2.reg .rsi = some (.lit 0) ∧
    wT.S2.reg .r14 = some (.load 1 0 8) ∧ wT.S2.reg .r15 = some (.lit 0) ∧
    (∀ w ∈ wT.S2.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 32 ≤ w.off ∧ w.off + w.n ≤ 40)) ∧
    keeps wT.S2 [.rbx, .rbp, .r12, .r13] = true := by heavy_decide

theorem wC_head : wC.S0.mem = [] ∧ wC.S0.reg .rsp = some (.ptr 0 8) ∧
    wC.S0.reg .r14 = some (.bin .add .W64 (.lit 480) (.reg .r14)) ∧
    wC.S0.reg .rdx = some (.ptr 0 1744) ∧
    keeps wC.S0 [.rbx, .rbp, .r12, .r13, .r15] = true ∧ wC.S0.vreg .mm0 = some maskLanes := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup.H32
