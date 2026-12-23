module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadLoop
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup16

/-!
# `fold_group::<16>`'s head: the walks (x86-64)

`FoldGroup16.code`. The frame's base `B` is `2784` below the entry's RSP: RSP after the prologue is
`B + 8`, `memset`'s return address at `B`.

- `wA` from the entry (directive 0): the prologue, the spills, `out` into R14, the `memset` of the
  columns (region 0 the frame from `B` with the stack argument, `2800` bytes; region 1 `memset`'s
  GOT slot).
- `wR` from `memset`'s return (21): `start` and the length reloaded, CL `1`, RAX the frame's
  `2224`, to the slot loop's head (26).
- `wL1` from the slot loop's head (26), the slot's index in R15: the slot read (region 1, at
  `r12 + 8 r15`) and its bounds checks, to the first load (35), or the panics (420, 425). Region 0
  is the frame's first `200` bytes.
- `wL2` from the first load (35): the slot's 64 words (region 1, at `rbp + 8 rdi`) turned into its
  8 columns at RBX (region 2), to the loop's head (26) while CL is odd, else past the loop (148).
- `wT` from past the loop (148): the `BitFold`'s checks (region 1 its words, the frame's `8` holding
  its address), the `memset` of the words' buffer (region 2 the GOT slot), or the panics (431, 438).
- `wC` from `memset`'s return (162): RBX to the nibble entries' second half, the mask broadcast
  (region 1 `.LCPI264_1`), RDX the columns' upper half, to the limb loop's head (166).
- `wP15`, `wP18`, `wP16`, `wP17` from the panics' blocks: the call of a stop entry.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup.H16

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- The code. -/
abbrev C := ProverX64V3Clmul.KeccakGkr.FoldGroup16.code

/-- The slot's entry, `r12 + 8 r15`. -/
def slotA : Sym := .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r15) (.lit 8))

/-- The slot's words, `rbp + 8 rdi`. -/
def wordsA : Sym := .bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rdi) (.lit 8))

def gotS : Sym := .label "memset@GOTPCREL"

def sA : SState :=
  ({ init [2800, 8] [(.rsp, .ptr 0 2784)] [] [] [(gotS, 1, 0)] with roRegions := [1] }).withKnownBytes
    1 0 8 (.label "memset")

def sR : SState := { init [2800] [(.rsp, .ptr 0 8)] with roRegions := [] }

def sL1 : SState :=
  { init [200, 8] [(.rsp, .ptr 0 8)] [] [] [(slotA, 1, 0)] with roRegions := [1] }

def sL2 : SState :=
  { init [200, 512, 512] [(.rsp, .ptr 0 8), (.rbx, .ptr 2 0)] [] [] [(wordsA, 1, 0)] with
    roRegions := [1] }

def sT : SState :=
  (({ init [200, 24, 8] [(.rsp, .ptr 0 8)] [] [] [(gotS, 2, 0)] with
    roRegions := [1, 2] }).withKnownBytes 2 0 8 (.label "memset")).withKnownBytes 0 8 8 (.ptr 1 (-32))

def sC : SState :=
  { init [200, 1] [(.rsp, .ptr 0 8)] [(".LCPI264_1", 1)] with roRegions := [1] }

end

set_option Elab.async false

sym_walk wA := run C (jumpTable C) [] 0 sA
sym_walk wR := run C (jumpTable C) [26] 21 sR
sym_walk wL1 := run C (jumpTable C) [35, 420, 425] 26 sL1
sym_walk wL2 := run C (jumpTable C) [26, 148] 35 sL2
sym_walk wT := run C (jumpTable C) [431, 438] 148 sT
sym_walk wC := run C (jumpTable C) [166] 162 sC
sym_walk wP15 := run C (jumpTable C) [] 420 stackS
sym_walk wP18 := run C (jumpTable C) [] 425 stackS
sym_walk wP16 := run C (jumpTable C) [] 431 stackS
sym_walk wP17 := run C (jumpTable C) [] 438 stackS


@[expose] public section

/-- The prologue's pushes, below the return address at the frame's `2784`, and the spills of RDI,
RDX and R9 at the frame's `8`, `16`, `24`. -/
def pushWrites : List (Reg64 × Nat) :=
  [(.rbp, 2776), (.r15, 2768), (.r14, 2760), (.r13, 2752), (.r12, 2744), (.rbx, 2736)]

def spillWrites : List (Reg64 × Nat) := [(.rdi, 8), (.rdx, 16), (.r9, 24)]

/-- The slot's word index, `r8 + slot · r13`. -/
def idxS : Sym := .bin .add .W64 (.reg .r8) (.bin .mul .W64 (.load 1 0 8) (.reg .r13))

/-- The loop's condition: CL odd. -/
def clOdd : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rcx) (.lit 1)) (.lit 0)).not

theorem wA_call : wA.S0.reg .rsp = some (.ptr 0 0) ∧ wA.S0.reg .rdi = some (.ptr 0 1712) ∧
    wA.S0.reg .rdx = some (.lit 1024) ∧ wA.S0.reg .rsi = some (.lit 0) ∧
    wA.S0.reg .rbp = some (.reg .rsi) ∧ wA.S0.reg .r12 = some (.reg .r8) ∧
    wA.S0.reg .r13 = some (.reg .rcx) ∧ wA.S0.reg .r14 = some (.load 0 2792 8) ∧
    wA.S0.reg .rbx = some (.ptr 0 1712) ∧ wA.S0.reg .r15 = some (.lit 0) ∧
    (∀ q ∈ pushWrites ++ spillWrites, ∀ j < 8, findWrite 0 (q.2 + j) wA.S0.mem = some (.reg q.1, j)) ∧
    (∀ w ∈ wA.S0.mem, w.r = 0 ∧ (w.off + w.n ≤ 32 ∨ 2736 ≤ w.off ∧ w.off + w.n ≤ 2784)) := by
  heavy_decide

theorem wR_head : wR.S0.mem = [] ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
    wR.S0.reg .rax = some (.ptr 0 2224) ∧
    wR.S0.reg .rcx = some (.bin .merge .W8 (.reg .rcx) (.lit 1)) ∧
    wR.S0.reg .r8 = some (.load 0 24 8) ∧ wR.S0.reg .rsi = some (.load 0 16 8) ∧
    keeps wR.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by heavy_decide

/-- A state of `wL1`'s leaves: no writes, RSP the frame's `8`, RDI the slot's word index, the loop's
registers kept. -/
def L1Ok (S : SState) : Prop := S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rdi = some idxS ∧ keeps S [.rax, .rbx, .rcx, .rsi, .rbp, .r8, .r12, .r13, .r14, .r15] = true

theorem wL1_states : L1Ok wL1.S0 ∧ L1Ok wL1.S1 := by
  unfold L1Ok
  heavy_decide

theorem wL2_body : colsOkAt wL2.S0 2 0 1 = true ∧ wL2.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ w ∈ wL2.S0.mem, (w.r = 2 ∧ w.off + w.n ≤ 512) ∨ (w.r = 0 ∧ 40 ≤ w.off ∧ w.off + w.n ≤ 200)) ∧
    wL2.S0.reg .rbx = some (.reg .rax) ∧ wL2.S0.reg .rcx = some (.lit 0) ∧
    wL2.S0.reg .r15 = some (.lit 1) ∧
    keeps wL2.S0 [.rax, .rsi, .rbp, .r8, .r12, .r13, .r14] = true := by heavy_decide

theorem wT_stops : wT.S0.reg .rsp = some (.ptr 0 8) ∧ wT.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem wT_memset : wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 0 176) ∧
    wT.S2.reg .rdx = some (.lit 1536) ∧ wT.S2.reg .rsi = some (.lit 0) ∧
    wT.S2.reg .rbx = some (.load 1 0 8) ∧ wT.S2.reg .r15 = some (.lit 0) ∧
    (∀ w ∈ wT.S2.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 32 ≤ w.off ∧ w.off + w.n ≤ 40)) ∧
    keeps wT.S2 [.rbp, .r12, .r13, .r14] = true := by heavy_decide

theorem wC_head : wC.S0.mem = [] ∧ wC.S0.reg .rsp = some (.ptr 0 8) ∧
    wC.S0.reg .rbx = some (.bin .add .W64 (.lit 480) (.reg .rbx)) ∧
    wC.S0.reg .rdx = some (.ptr 0 1744) ∧
    keeps wC.S0 [.rbp, .r12, .r13, .r14, .r15] = true ∧ wC.S0.vreg .mm0 = some maskLanes := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup.H16
