module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ByteNorm
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadFacts
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadFacts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.ByteNorm
public meta import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.FoldGroup8

/-!
# `fold_group::<8>`'s head: the walks (x86-64)

`FoldGroup8.code`. Region 0 of every walk is the frame: from `2240` below the entry's RSP to its
return address, `2248` bytes, so that RSP after the prologue is frame offset `8` and frame offset `0`
is `memset`'s return address.

- `wA` from the entry (directive 0): the prologue and the slot's bounds checks, to the first load
  (13), or `slice_index_fail` (stop entries) on a slot's words outside `committed`. Region 1 the
  `BitFold`'s words `32` to `56`.
- `wB` from the first load (13): the slot's 64 words (region 2, at `rsi + 8 rcx`) turned into the
  columns at frame offset `160`, the `BitFold`'s checks (`assert_failed` on a mismatch), to the call
  of `memset` through its GOT slot (region 3). Region 4 the stack argument `out`.
- `wP13`, `wP2`, `wP15`, `wP16` from the panics' blocks (392, 398, 404, 413): the call of a
  stop entry.
- `wC` from `memset`'s return (138): the nibble entries' address plus `480`, the mask broadcast
  (region 1 `.LCPI265_1`), to the limb loop's head (141).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The code. -/
abbrev C8 := ProverX64V3Clmul.KeccakGkr.FoldGroup8.code

/-- The slot's words' address at the first load, `rsi + 8 rcx`. -/
def wordsA : Sym := .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rcx) (.lit 8))

/-- At the entry: region 0 the frame, RSP at its offset `2240`; region 1 the `BitFold`'s words. -/
def sA : SState :=
  { init [2248, 24] [(.rsp, .ptr 0 2240), (.rdi, .ptr 1 (-32))] with roRegions := [1] }

/-- At the first load: the frame with the stack argument `out` (RSP at `8`), the `BitFold`'s words,
the slot's words, `memset`'s GOT slot. -/
def sB : SState :=
  ({ init [2256, 24, 512, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 (-32))] [] []
      [(wordsA, 2, 0), (.label "memset@GOTPCREL", 3, 0)] with roRegions := [1, 2, 3] }).withKnownBytes
    3 0 8 (.label "memset")

/-- At `memset`'s return: the frame (RSP at `8`), the mask. -/
def sC : SState :=
  { init [2248, 1] [(.rsp, .ptr 0 8)] [(".LCPI265_1", 1)] with roRegions := [1] }

end

set_option Elab.async false

sym_walk wA := run C8 (jumpTable C8) [13, 392, 398] 0 sA
sym_walk wB := run C8 (jumpTable C8) [404, 413] 13 sB
sym_walk wC := run C8 (jumpTable C8) [141] 138 sC
sym_walk wP13 := run C8 (jumpTable C8) [] 392 stackS
sym_walk wP2 := run C8 (jumpTable C8) [] 398 stackS
sym_walk wP15 := run C8 (jumpTable C8) [] 404 stackS
sym_walk wP16 := run C8 (jumpTable C8) [] 413 stackS

@[expose] public section

/-- Byte `q` of column `c` at frame offset `160 + 64 c + q` is byte `c` of the slot's word at step
`stepOf q` (region 2). -/
def colsOk (S : SState) : Bool :=
  (List.range 8).all fun c ↦ (List.range 64).all fun q ↦
    match findWrite 0 (160 + 64 * c + q) S.mem with
    | some (v, idx) => idx < 8 && bnorm v idx == some (.ld 2 (8 * ProverAsm.Model.KeccakGkr.stepOf q) c)
    | none => false

/-- The slot's word index, `r9 + rcx · r8`. -/
def idxS : Sym := .bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .rcx) (.reg .r8))

/-- The prologue's pushes: `r15`, `r14`, `r12`, `rbx` below the return address. -/
def pushWrites : List (Reg64 × Nat) := [(.r15, 2232), (.r14, 2224), (.r12, 2216), (.rbx, 2208)]

/-- The prologue's writes: the pushes, each the register's atom. -/
abbrev PushesOk (S : SState) : Prop :=
  ∀ q ∈ pushWrites, ∀ j < 8, findWrite 0 (q.2 + j) S.mem = some (.reg q.1, j)

/-- The mask's lanes: the byte at the label in each byte. -/
def maskLanes : List Sym := mkLanes 4 fun _ ↦ rep8 (mkUn .trunc .W8 (.load 1 0 1))

theorem wA_stops : wA.S0.reg .rsp = some (.ptr 0 8) := by heavy_decide

theorem wB_stops : wB.S0.reg .rsp = some (.ptr 0 8) ∧ wB.S1.reg .rsp = some (.ptr 0 8) := by
  heavy_decide

theorem wA_at13 : PushesOk wA.S1 ∧ (∀ w ∈ wA.S1.mem, w.r = 0 ∧ 2208 ≤ w.off ∧ w.off + w.n ≤ 2240) ∧
    wA.S1.reg .rsp = some (.ptr 0 8) ∧ wA.S1.reg .rcx = some idxS ∧
    keeps wA.S1 [.rdx, .rbx, .rbp, .rsi, .r8, .r9, .r12, .r13, .r14, .r15] = true ∧
    wA.S1.reg .rdi = some (.ptr 1 (-32)) := by heavy_decide

theorem wB_memset : colsOk wB.S2 = true ∧
    (∀ w ∈ wB.S2.mem, w.r = 0 ∧ w.off + w.n ≤ 672) ∧
    (∀ j < 8, findWrite 0 j wB.S2.mem = some (.retAddr, j)) ∧
    wB.S2.reg .rsp = some (.ptr 0 0) ∧ wB.S2.reg .rdi = some (.ptr 0 672) ∧
    wB.S2.reg .rdx = some (.lit 1536) ∧ wB.S2.reg .rsi = some (.lit 0) ∧
    wB.S2.reg .rbx = some (.load 0 2248 8) ∧ wB.S2.reg .r14 = some (.load 1 0 8) ∧
    wB.S2.reg .r12 = some (.lit 0) ∧ wB.S2.reg .r15 = some (.ptr 0 192) ∧
    keeps wB.S2 [.rbp, .r13] = true := by heavy_decide

theorem wC_head : wC.S0.mem = [] ∧ wC.S0.reg .rsp = some (.ptr 0 8) ∧
    wC.S0.reg .r14 = some (.bin .add .W64 (.lit 480) (.reg .r14)) ∧
    keeps wC.S0 [.rbx, .rbp, .r12, .r13, .r15] = true ∧ wC.S0.vreg .mm0 = some maskLanes := by
  heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
