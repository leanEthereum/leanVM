module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import ProverX64V3Clmul.Mle.FoldLadder.Exec
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public meta import Elf.X64.Sym.WalkCmd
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
- the panics' walks: `wP287`, `wP293`, `wP303`, `wP309`, `wP315`.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Field.MultilinearMleEval
open ProverX64V3Clmul.Mle.FoldLadder (withAtoms)

@[expose] public section

/-- `mle_eval`'s reduction table. -/
def evalConst : Label := ".LCPI751_0"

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
  initRo [1] [168, 16] [(.rsp, .ptr 0 8)] [(evalConst, 1)] [alignFactAt 0 56 16, alignFact 1 16]

/-- At `L37`: region 0 `table[i]` and `table[i + 1]` at `R12 + 8 RAX`. -/
def kPreS : SState :=
  { init [16] [] (aliases := [(.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 8)), 0, 0)])
    with roRegions := [0] }

/-- At 224: region 0 the entry at `RDX - 16`, region 1 the frame, RSP at its offset `8`. -/
def kPostS : SState :=
  withAtoms (init [24, 168] [(.rsp, .ptr 1 8)]
    (aliases := [(.reg .rdx, 0, 16)])) [.mm3]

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

/-- At 158: region 0 the row's value at `RAX + 8 R9`, XMM2 its atoms. -/
def rowEndS : SState :=
  withAtoms (init [24] []
    (aliases := [(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r9) (.lit 8)), 0, 0)])) [.mm2]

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
sym_walk wDot := run code (jumpTable code) [92, 139] 92 dotS
sym_walk wRowEnd := run code (jumpTable code) [85, 247] 158 rowEndS
sym_walk wL24 := run code (jumpTable code) [] 247 callS
sym_walk wFree := run code (jumpTable code) [278] 261 (gotS "free")
sym_walk wRet := run code (jumpTable code) [] 265 callS
sym_walk wEpi := run code (jumpTable code) [] 278 callS
sym_walk wP287 := run code (jumpTable code) [] 287 stopS
sym_walk wP293 := run code (jumpTable code) [] 293 callS
sym_walk wP303 := run code (jumpTable code) [] 303 stopS
sym_walk wP309 := run code (jumpTable code) [] 309 stopS
sym_walk wP315 := run code (jumpTable code) [] 315 stopS

end ProverX64V3Clmul.Mle.MleEval
