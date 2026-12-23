module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverX64V3Clmul.Mle.FoldLadder.Exec
public import ProverX64V3Clmul.Mle.MleEval.Site
public import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import ProverX64V3Clmul.Pool.MleEvalPar.EvalExec
public meta import ProverX64V3Clmul.Pool.MleEvalPar.EvalExec
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Mle.MleEval.Site
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import ProverX64V3Clmul.Mle.FoldLadder.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval

/-!
# `mle_eval`'s walks (x86-64)

`MultilinearMleEval.code` (directives as its indices): six pushes and `sub $104, %rsp`, a frame of
`152` bytes. Every walk but the loops' runs in the frame's environment: region 0 the `168` bytes
from `160` below the entry's RSP (a call's return address at `0`, the locals `8(%rsp)` to
`96(%rsp)` at `16` to `104`, the pushes at `112` to `152`, the entry's return address at `160`),
its offset `56` (`48(%rsp)`) `16`-aligned (`vmovaps`, `vmovdqa` at `48(%rsp)`).

- `wEntry` from the entry: the assert `|table| = 1 << |point|` (to `L44`, 287), then `|point| > 2`
  to `L11` (25), `|point| = 0` to `L43` (56), else `capacity_overflow` (never: the table is short)
  or `L33` (165);
- `wA` from `L43`: `table[0]` and two zero words stored at the result, the epilogue, `ret`;
- `wB` from `L33`: `n = |table| / 2`, none to `L34` (266, never), the point's first coordinate spilled
  at `48(%rsp)` and `16(%rcx)` in R13, `malloc(24 n)` (back at 178);
- `wB2` from 178: a null result to `L45` (315), else to the loop's head `L37` (192), XMM6 and XMM0
  the coordinate, XMM1 the reduction's table `.LCPI751_0`;
- `wKPre` from `L37`: the bounds check (to `L38`, 303, never), `table[i]`, `table[i + 1]`, their
  sum in XMM2, up to the product (199); the product (199 to 223) is not the executor's;
- `wKPost` from 224: the entry `interp_k` stored at `RDX - 16`, back to `L37` or on to `L41` (268);
- `wL41` from `L41`: the `Vec` `(n, buf, n)` at `24(%rsp)`, `fold_ladder(out, &vec, point[1..])`
  (back at 278);
- `wC` from `L11`: `L = min(|point|, 10)`, `packed_eq(&low, point[..L])` (back at 35);
- `wC2` from 35: `R = |table| >> L` rows, none to `L12` (62, never), `malloc(24 R)` (back at 48);
- `wC3` from 48: a null result to `L16` (309), else to `L18` (67) (`L14`, 53, never);
- `wC4` from `L18`: the assert `8 |low| = 2^L` (to `L29`, 293), no chunk to `L27` (234, never), else
  the row loop's set-up, to `L21` (85);
- `wRow` from `L21`: the sums zero, to `L22` (92);
- `wDot` from `L22`: one chunk of eight weights against eight words of the row, back to `L22` or
  past the last to 139, the sums' halves folded; the reductions (139 to 157) are not the
  executor's;
- `wRowEnd` from 158: the row's value stored at `RAX + 24 h`, to `L21` or `L24` (247);
- `wL24` from `L24`: the `Vec` `(R, buf, R)` at `24(%rsp)`, `fold_ladder(out, &vec, point[L..])`
  (back at 261);
- `wFree` from 261: `low`'s buffer to `free` (back at 265) unless its capacity is `0` (to `L42`,
  278); `wRet` from 265 and `wEpi` from `L42`: the epilogue, `ret`;
- the panics' walks: `wP287` (the assert), `wP309`, `wP315` (`handle_error`); the other panics
  (`L29`, 293; `L38`, 303) are dead.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearMleEval
open ProverX64V3Clmul.Mle.FoldLadder (withAtoms)

@[expose] public section

/-- `mle_eval`'s reduction table. -/
def reduceConst : Label := ".LCPI751_0"

/-- The frame's environment, RSP at offset `o`. -/
def frameS (o : Nat) : SState := init [168] [(.rsp, .ptr 0 o)] (bounds := [alignFactAt 0 56 16])

/-- At the entry. -/
def entryS : SState := frameS 160

/-- At `L43`: region 1 `table[0]`, region 2 the result. -/
def aS : SState :=
  initRo [1] [168, 8, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rdi, .ptr 2 0)]

/-- At `L33`: region 1 the point's first coordinate, region 2 `malloc`'s GOT slot. -/
def bS : SState :=
  (initRo [1, 2] [168, 24, 8] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 0)] (bounds := [alignFactAt 0 56 16])
    (aliases := [(.label "malloc@GOTPCREL", 2, 0)])).withKnownBytes 2 0 8 (.label "malloc")

/-- After `malloc` in path B: region 1 the reduction's table. -/
def b2S : SState :=
  initRo [1] [168, 16] [(.rsp, .ptr 0 8)] [(reduceConst, 1)] [alignFactAt 0 56 16, alignFact 1 16]

/-- At `L37`: region 0 `table[i]` and `table[i + 1]` at `R12 + 8 RAX`; XMM0, XMM1, XMM6 (the
coordinate and the table) their atoms. -/
def kPreS : SState :=
  withAtoms
    { init [16] [] (aliases := [(.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 8)), 0, 0)])
      with roRegions := [0] } [.mm0, .mm1, .mm6]

/-- At 224: region 0 the entry at `RDX - 16`, region 1 the frame, RSP at its offset `8`. -/
def kPostS : SState :=
  withAtoms (init [24, 168] [(.rsp, .ptr 1 8)]
    (aliases := [(.reg .rdx, 0, 16)])) [.mm0, .mm1, .mm3, .mm6]

/-- After a call: RSP the frame's offset `8`. -/
def callS : SState := frameS 8

/-- At `L41` and `L24`, `L11`: RSP the frame's offset `8`. -/
def gotS (l : Label) : SState :=
  (initRo [1] [168, 8] [(.rsp, .ptr 0 8)] (bounds := [alignFactAt 0 56 16])
    (aliases := [(.label (l ++ "@GOTPCREL"), 1, 0)])).withKnownBytes 1 0 8 (.label l)

/-- At `L18`: region 1 the reduction's table. -/
def c4S : SState := b2S

/-- At `L22`: region 0 the chunk's weights (`R9 - 160`), region 1 its eight words of the row
(`R12 + R10`), XMM0 to XMM3 their atoms. -/
def dotS : SState :=
  withAtoms
    (initRo [0, 1] [192, 64]
      (aliases := [(.reg .r9, 0, 160),
        (.bin .add .W64 (.reg .r12) (.reg .r10), 1, 0)])) [.mm0, .mm1, .mm2, .mm3]

/-- At 129, past the last chunk: XMM0 to XMM3 their atoms. -/
def foldS : SState := withAtoms (init [] []) [.mm0, .mm1, .mm2, .mm3]

/-- `3 h`, as `leaq (%rcx,%rcx,2)` computes it. -/
def row3 : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))

/-- At 157: region 0 the row's value at `RAX + 8 (3 RCX)`, XMM0 and XMM2 their atoms. -/
def rowEndS : SState :=
  withAtoms (init [24] []
    (aliases := [(.bin .add .W64 (.reg .rax) (.bin .mul .W64 row3 (.lit 8)), 0, 0)])) [.mm0, .mm2]

/-- Before a call of a stop entry: region 0 the return slot, RSP its end. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [25, 56, 165, 287] 0 entryS
sym_walk wA := run code (jumpTable code) [] 56 aS
sym_walk wB := run code (jumpTable code) [266] 165 bS
sym_walk wB2 := run code (jumpTable code) [192, 315] 178 b2S
sym_walk wKPre := run code (jumpTable code) [199, 303] 192 kPreS
sym_walk wKPost := run code (jumpTable code) [192, 268] 224 kPostS
sym_walk wL41 := run code (jumpTable code) [] 268 callS
sym_walk wC := run code (jumpTable code) [] 25 callS
sym_walk wC2 := run code (jumpTable code) [62] 35 (gotS "malloc")
sym_walk wC3 := run code (jumpTable code) [309, 67, 53] 48 callS
sym_walk wC4 := run code (jumpTable code) [85, 293, 234] 67 c4S
sym_walk wRow := run code (jumpTable code) [92] 85 (withAtoms (init [] []) [.mm0])
sym_walk wDot := run code (jumpTable code) [92, 129] 92 dotS
sym_walk wFold := run code (jumpTable code) [139] 129 foldS
sym_walk wRowEnd := run code (jumpTable code) [85, 247] 157 rowEndS
sym_walk wL24 := run code (jumpTable code) [] 247 callS
sym_walk wFree := run code (jumpTable code) [278] 261 (gotS "free")
sym_walk wRet := run code (jumpTable code) [] 265 callS
sym_walk wEpi := run code (jumpTable code) [] 278 callS
sym_walk wP287 := run code (jumpTable code) [] 287 stopS
sym_walk wP309 := run code (jumpTable code) [] 309 stopS
sym_walk wP315 := run code (jumpTable code) [] 315 stopS

@[expose] public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)
open ProverX64V3Clmul.Pool.MleEvalPar.Eval (acc0L acc1L acc2L xl xr)

/-- `1 << |point|`. -/
def pow2S : Sym := .bin .shl .W64 (.lit 1) (.reg .r8)

/-- The entry's writes: `1 << |point|` at `24(%rsp)`, the table's length at `88(%rsp)`, the pushes. -/
def entryWrites : List Write :=
  [⟨0, 32, 8, pow2S⟩, ⟨0, 96, 8, .reg .rdx⟩, ⟨0, 112, 8, .reg .rbx⟩, ⟨0, 120, 8, .reg .r12⟩,
    ⟨0, 128, 8, .reg .r13⟩, ⟨0, 136, 8, .reg .r14⟩, ⟨0, 144, 8, .reg .r15⟩, ⟨0, 152, 8, .reg .rbp⟩]

/-- The result's stores at `L43`: `table[0]` and two zero words. -/
def aWrites : List Write := [⟨2, 16, 8, .lit 0⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 0, 8, .load 1 0 8⟩]

/-- `|table| / 2`. -/
def halfS : Sym := .bin .shr .W64 (.reg .r15) (.lit 1)

/-- `24 x`, as `leaq (,x,8)` then `leaq (a,a,2)` compute it. -/
def x24 (x : Sym) : Sym := .bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 x (.lit 8)) (.lit 2))

/-- Path B's spills before `malloc`: the return address, the point at `8(%rsp)`, its first
coordinate's low 16 bytes at `48(%rsp)`, the result at `16(%rsp)`. -/
def bWrites : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .ptr 1 0⟩, ⟨0, 64, 8, .load 1 8 8⟩, ⟨0, 56, 8, .load 1 0 8⟩,
    ⟨0, 24, 8, .reg .rdi⟩]

/-- An entry `interp_k`'s stores. -/
def kWrites : List Write :=
  [⟨0, 16, 8, .reg .r13⟩, ⟨0, 8, 8, .vreg .mm3 1⟩, ⟨0, 0, 8, .bin .xor .W64 (.reg .r9) (.reg .r8)⟩]

/-- The `Vec` `(n, buf, n)` for `fold_ladder` at `24(%rsp)`. -/
def l41Writes : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 48, 8, .reg .r14⟩, ⟨0, 40, 8, .reg .rbp⟩, ⟨0, 32, 8, .reg .r14⟩]

/-- `L = min(|point|, 10)`. -/
def lvS : Sym := .ite (.cmp .ult .W64 (.reg .rbx) (.lit 10)) (.reg .rbx) (.lit 10)

/-- The rows `R = (|table| & -(1 << L)) >> L`. -/
def rowsS : Sym :=
  .bin .shr .W64 (.bin .and .W64 (.reg .r15) (.un .neg .W64 (.bin .shl .W64 (.lit 1) (.reg .r13)))) (.reg .r13)

/-- The chunks: `min(2^L >> 3, |low|)`. -/
def chunksS : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .shr .W64 (.reg .r14) (.lit 3)) (.load 0 88 8))) (.load 0 88 8)
    (.bin .shr .W64 (.reg .r14) (.lit 3))

/-- A row's value's stores at `RAX + 24 RCX`. -/
def rowWrites : List Write := [⟨0, 16, 8, .reg .r11⟩, ⟨0, 8, 8, .vreg .mm2 1⟩, ⟨0, 0, 8, .vreg .mm2 0⟩]

/-- The `Vec` `(R, buf, R)` for `fold_ladder` at `24(%rsp)`. -/
def l24Writes : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 48, 8, .reg .rcx⟩, ⟨0, 40, 8, .reg .rax⟩, ⟨0, 32, 8, .load 0 56 8⟩]

/-- `3 L`, as `leaq (,%r13,2)` then `addq %r13` compute it. -/
def l3S : Sym := .bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))

end

public section

open ProverX64V3Clmul.Pool.GPowers (keepsAll)
open ProverX64V3Clmul.Mle.FoldLadder (pushedAt)
open ProverX64V3Clmul.Pool.MleEvalPar.Eval (acc0L acc1L acc2L xl xr)

theorem entry_mem : wEntry.S0.mem = entryWrites ∧ wEntry.S1.mem = entryWrites ∧
    wEntry.S2.mem = entryWrites ∧ wEntry.S3.mem = entryWrites ∧
    wEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wEntry.S4.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem entry_regs : ∀ S ∈ [wEntry.S1, wEntry.S2, wEntry.S3],
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.reg .r8) ∧ S.reg .r12 = some (.reg .rsi) ∧
    S.reg .r15 = some (.reg .rdx) ∧ keepsAll S [.rcx, .rdi, .rbp, .r13, .r14] = true := by
  decide +kernel

theorem entryWrites_in : ∀ w ∈ entryWrites, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 160 := by decide

theorem entryWrites_pushed : ∀ j < 6, ∀ t < 8,
    findWrite 0 (112 + 8 * j + t) entryWrites = some (.reg (pushedAt j), t) := by
  decide

theorem a_out : wA.S0.mem = aWrites ∧ wA.S0.reg .rsp = some (.ptr 0 168) ∧
    ∀ j < 6, wA.S0.reg (pushedAt j) = some (.load 0 (112 + 8 * j) 8) := by
  decide +kernel

theorem aWrites_find : ∀ t < 8, findWrite 2 (0 + t) aWrites = some (.load 1 0 8, t) ∧
    findWrite 2 (8 + t) aWrites = some (.lit 0, t) ∧ findWrite 2 (16 + t) aWrites = some (.lit 0, t) := by
  decide

theorem aWrites_in : ∀ w ∈ aWrites, w.r = 2 ∧ w.off + w.n ≤ 24 := by decide

theorem b_out : wB.S1.mem = bWrites ∧ wB.S1.reg .rsp = some (.ptr 0 0) ∧
    wB.S1.reg .rdi = some (x24 halfS) ∧ wB.S1.reg .rbp = some (x24 halfS) ∧
    wB.S1.reg .r14 = some halfS ∧ wB.S1.reg .r13 = some (.load 1 16 8) ∧
    keepsAll wB.S1 [.rbx, .r12, .r15] = true := by
  decide +kernel

theorem bWrites_in : ∀ w ∈ bWrites, w.r = 0 ∧ w.off + w.n ≤ 72 := by decide

theorem bWrites_find : ∀ t < 8, findWrite 0 (16 + t) bWrites = some (.ptr 1 0, t) ∧
    findWrite 0 (24 + t) bWrites = some (.reg .rdi, t) ∧
    findWrite 0 (56 + t) bWrites = some (.load 1 0 8, t) ∧
    findWrite 0 (64 + t) bWrites = some (.load 1 8 8, t) := by
  decide

theorem b2_loop : wB2.S1.mem = [] ∧ wB2.S1.reg .rax = some (.lit 0) ∧
    wB2.S1.reg .rcx = some (.bin .and .W64 (.bin .add .W64 (.reg .r15) (.lit 1)) (.lit 18446744073709551614)) ∧
    wB2.S1.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rax)) ∧
    wB2.S1.reg .rsi = some (.bin .add .W64 (.reg .r14) (.reg .r14)) ∧
    wB2.S1.reg .rdi = some (.load 0 24 8) ∧ wB2.S1.reg .rbp = some (.reg .rax) ∧
    wB2.S1.reg .rsp = some (.ptr 0 8) ∧ keepsAll wB2.S1 [.rbx, .r12, .r13, .r14, .r15] = true ∧
    wB2.S1.vreg .mm6 = some [.load 0 56 8, .load 0 64 8] ∧
    wB2.S1.vreg .mm1 = some [.load 1 0 8, .load 1 8 8] ∧ wB2.S1.vreg .mm0 = some [.reg .r13] ∧
    wB2.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem kPre_out : wKPre.S1.mem = [] ∧ wKPre.S1.reg .r8 = some (.load 0 0 8) ∧
    wKPre.S1.reg .r9 = some (.bin .xor .W64 (.load 0 8 8) (.load 0 0 8)) ∧
    keepsAll wKPre.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r12, .r13, .r14, .r15] = true ∧
    wKPre.S1.vreg .mm2 = some [.bin .xor .W64 (.load 0 8 8) (.load 0 0 8)] ∧
    wKPre.S1.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧ wKPre.S1.vreg .mm1 = some (mkLanes 8 (.vreg .mm1)) ∧
    wKPre.S1.vreg .mm6 = some (mkLanes 8 (.vreg .mm6)) ∧ wKPre.S0.reg .rsp = some (.reg .rsp) := by
  decide +kernel

theorem kPost_out : wKPost.S0.mem = kWrites ∧ wKPost.S1.mem = kWrites ∧
    wKPost.S0.reg .rax = some (.bin .add .W64 (.lit 2) (.reg .rax)) ∧
    wKPost.S0.reg .rdx = some (.bin .add .W64 (.lit 24) (.reg .rdx)) ∧
    keepsAll wKPost.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r12, .r13, .r14, .r15] = true ∧
    wKPost.S1.reg .rcx = some (.load 1 16 8) ∧ wKPost.S1.reg .rsp = some (.ptr 1 8) ∧
    wKPost.S0.reg .rsp = some (.ptr 1 8) ∧
    keepsAll wKPost.S1 [.rbx, .rsi, .rdi, .rbp, .r12, .r13, .r14, .r15] = true ∧
    (∀ S ∈ [wKPost.S0, wKPost.S1], S.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧
      S.vreg .mm1 = some (mkLanes 8 (.vreg .mm1)) ∧ S.vreg .mm6 = some (mkLanes 8 (.vreg .mm6))) := by
  decide +kernel

theorem kWrites_in : ∀ w ∈ kWrites, w.r = 0 ∧ w.off + w.n ≤ 24 := by decide

theorem kWrites_find : ∀ t < 8, findWrite 0 (0 + t) kWrites = some (.bin .xor .W64 (.reg .r9) (.reg .r8), t) ∧
    findWrite 0 (8 + t) kWrites = some (.vreg .mm3 1, t) ∧
    findWrite 0 (16 + t) kWrites = some (.reg .r13, t) := by
  decide

theorem l41_out : wL41.S0.mem = l41Writes ∧ wL41.S0.reg .rsp = some (.ptr 0 0) ∧
    wL41.S0.reg .rsi = some (.ptr 0 32) ∧
    wL41.S0.reg .rdx = some (.bin .add .W64 (.lit 24) (.reg .rcx)) ∧
    wL41.S0.reg .rcx = some (.bin .sub .W64 (.reg .rbx) (.lit 1)) ∧
    keepsAll wL41.S0 [.rdi, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

theorem l41Writes_in : ∀ w ∈ l41Writes, w.r = 0 ∧ w.off + w.n ≤ 56 := by decide

theorem l41Writes_find : ∀ t < 8, findWrite 0 (0 + t) l41Writes = some (.retAddr, t) ∧
    findWrite 0 (32 + t) l41Writes = some (.reg .r14, t) ∧
    findWrite 0 (40 + t) l41Writes = some (.reg .rbp, t) ∧
    findWrite 0 (48 + t) l41Writes = some (.reg .r14, t) := by
  decide

theorem epi_out : ∀ S ∈ [wEpi.S0, wRet.S0], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 168) ∧
    ∀ j < 6, S.reg (pushedAt j) = some (.load 0 (112 + 8 * j) 8) := by
  decide +kernel

theorem c_out : wC.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .reg .rcx⟩, ⟨0, 24, 8, .reg .rdi⟩] ∧
    wC.S0.reg .rsp = some (.ptr 0 0) ∧ wC.S0.reg .rdi = some (.ptr 0 72) ∧
    wC.S0.reg .rsi = some (.reg .rcx) ∧ wC.S0.reg .rdx = some lvS ∧ wC.S0.reg .r13 = some lvS ∧
    keepsAll wC.S0 [.rbx, .rbp, .r12, .r14, .r15] = true := by
  decide +kernel

theorem c2_out : wC2.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 56, 8, rowsS⟩] ∧
    wC2.S1.reg .rsp = some (.ptr 0 0) ∧ wC2.S1.reg .rdi = some (x24 rowsS) ∧
    wC2.S1.reg .rbp = some (x24 rowsS) ∧ wC2.S1.reg .r14 = some (.bin .shl .W64 (.lit 1) (.reg .r13)) ∧
    wC2.S1.reg .r15 = some (.bin .and .W64 (.reg .r15) (.un .neg .W64 (.bin .shl .W64 (.lit 1) (.reg .r13)))) ∧
    keepsAll wC2.S1 [.rbx, .r12, .r13] = true := by
  decide +kernel

theorem c3_out : wC3.S1.mem = [] ∧ wC3.S1.reg .rsp = some (.ptr 0 8) ∧
    wC3.S1.reg .rdi = some (.load 0 24 8) ∧
    keepsAll wC3.S1 [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧
    wC3.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem c4_out : wC4.S2.mem = [] ∧ wC4.S2.reg .rcx = some (.lit 0) ∧
    wC4.S2.reg .rdx = some (.bin .shl .W64 chunksS (.lit 6)) ∧
    wC4.S2.reg .rsi = some (.bin .add .W64 (.lit 160) (.load 0 80 8)) ∧
    wC4.S2.reg .r8 = some (.bin .mul .W64 (.reg .r14) (.lit 8)) ∧
    wC4.S2.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wC4.S2 [.rax, .rbx, .rdi, .rbp, .r12, .r13, .r14, .r15] = true ∧
    wC4.S2.vreg .mm0 = some [.load 1 0 8, .load 1 8 8] ∧ wC4.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem row_out : wRow.S0.mem = [] ∧ wRow.S0.reg .r9 = some (.reg .rsi) ∧
    wRow.S0.reg .r10 = some (.lit 0) ∧
    keepsAll wRow.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14, .r15] = true ∧
    wRow.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧ wRow.S0.vreg .mm1 = some [.lit 0, .lit 0] ∧
    wRow.S0.vreg .mm2 = some [.lit 0, .lit 0] ∧ wRow.S0.vreg .mm3 = some [.lit 0, .lit 0] := by
  decide +kernel

theorem dot_out : wDot.S0.mem = [] ∧ wDot.S0.reg .r9 = some (.bin .add .W64 (.lit 192) (.reg .r9)) ∧
    wDot.S0.reg .r10 = some (.bin .add .W64 (.lit 64) (.reg .r10)) ∧
    keepsAll wDot.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14, .r15] = true ∧
    wDot.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧ wDot.S0.vreg .mm1 = some acc2L ∧
    wDot.S0.vreg .mm2 = some acc1L ∧ wDot.S0.vreg .mm3 = some acc0L := by
  decide +kernel

theorem fold_out : wFold.S0.mem = [] ∧
    wFold.S0.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.reg .r14)) ∧
    keepsAll wFold.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r12, .r13, .r14] = true ∧
    wFold.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) ∧
    wFold.S0.vreg .mm1 = some [xl .mm1 2 0, xl .mm1 3 1] ∧
    wFold.S0.vreg .mm2 = some [xl .mm3 3 1, xl .mm2 3 1] ∧
    wFold.S0.vreg .mm3 = some [.bin .shr .W64 (xl .mm3 3 1) (.lit 60), .bin .shr .W64 (xl .mm2 3 1) (.lit 60)] ∧
    wFold.S0.vreg .mm4 = some [xl .mm3 2 0, xl .mm2 2 0] := by
  decide +kernel

theorem rowEnd_out : wRowEnd.S0.mem = rowWrites ∧
    wRowEnd.S0.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    wRowEnd.S0.reg .r12 = some (.bin .add .W64 (.reg .r8) (.reg .r12)) ∧
    keepsAll wRowEnd.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r13, .r14, .r15] = true ∧
    wRowEnd.S0.vreg .mm0 = some (mkLanes 8 (.vreg .mm0)) := by
  decide +kernel

theorem rowWrites_in : ∀ w ∈ rowWrites, w.r = 0 ∧ w.off + w.n ≤ 24 := by decide

theorem rowWrites_find : ∀ t < 8, findWrite 0 (0 + t) rowWrites = some (.vreg .mm2 0, t) ∧
    findWrite 0 (8 + t) rowWrites = some (.vreg .mm2 1, t) ∧
    findWrite 0 (16 + t) rowWrites = some (.reg .r11, t) := by
  decide

theorem l24_out : wL24.S0.mem = l24Writes ∧ wL24.S0.reg .rsp = some (.ptr 0 0) ∧
    wL24.S0.reg .rsi = some (.ptr 0 32) ∧
    wL24.S0.reg .rdx = some (.bin .add .W64 (.load 0 16 8) (.bin .mul .W64 l3S (.lit 8))) ∧
    wL24.S0.reg .rcx = some (.bin .sub .W64 (.reg .rbx) (.reg .r13)) ∧
    keepsAll wL24.S0 [.rdi, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

theorem l24Writes_in : ∀ w ∈ l24Writes, w.r = 0 ∧ w.off + w.n ≤ 56 := by decide

theorem l24Writes_find : ∀ t < 8, findWrite 0 (0 + t) l24Writes = some (.retAddr, t) ∧
    findWrite 0 (32 + t) l24Writes = some (.load 0 56 8, t) ∧
    findWrite 0 (40 + t) l24Writes = some (.reg .rax, t) ∧
    findWrite 0 (48 + t) l24Writes = some (.reg .rcx, t) := by
  decide

theorem free_out : wFree.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wFree.S1.reg .rsp = some (.ptr 0 0) ∧
    wFree.S1.reg .rdi = some (.load 0 80 8) ∧
    keepsAll wFree.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧
    wFree.S0.mem = [] ∧ wFree.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wFree.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

theorem stops_out : ∀ S ∈ [wP287.S0, wP309.S0, wP315.S0],
    S.mem = [⟨0, 0, 8, .retAddr⟩] := by
  decide +kernel

theorem code_len : 224 ≤ code.length := by decide +kernel

theorem k_eq : ProverX64V3Clmul.Pool.slice code 199 25 = kProg := by decide +kernel

theorem rowTail_eq : ProverX64V3Clmul.Pool.slice code 139 18 = rowTailProg := by decide +kernel

end

end ProverX64V3Clmul.Mle.MleEval
