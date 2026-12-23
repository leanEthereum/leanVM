module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Layout.FillJob.Deref
public import ProverAsm.Layout.FillJob.Block.Shape

/-!
# `DEREF`'s block closure: its cuts

The block closure of `DEREF`'s trampoline (`Closure0Closure23.code`, `FillJobDeref.derefHd` = 67 to `derefTl` =
732) as a function entered with `fsz = 8` (`Block.Base`): region 0 is the trampoline's frame from RSP − 8, `4168 + 8`
bytes, so the frame slot `o(%rsp)` is offset `o + 8` of region 0.

The closure fills rows `j < count` of the block's buffer (`328(%rsp)`, column `c` at `328 + 256 c`), each row
`32 t + j` of the trace's `DEREF` rows: the row (`Drow`, 24 bytes, entry `i mod 2^14` of chunk `i / 2^14`), its
instruction (the program's `Op` at `pc`, 48 bytes, tag `3`, its mode's byte at `1`), the pointer cell's low limb
(`fp + o1`) and the local cell's three limbs (`fp + o3`) (`u32` sums: the memory's page `addr / 2^16`, its cell
`addr mod 2^16`, 32 bytes, or `Cell::UNWRITTEN` when the page is past the pages or null), then nine values
`FillCtx::g_at x` (`pc`, `fp`, `o1`, `o2`, `o3`, `r1`, `r2`, `r3`, `bytecode_read`: the sites `s = 1 … 9`), each
as `SET`'s (`Block.Set.Cuts`).

The regions, every cut: 0 the frame; 1 the closure (16 bytes: the word holding `ctx`, the rows); 2 the word holding
`ctx`; 3 `ctx`'s 96 bytes; 4 the rows' `Rows` (32 bytes); 5 `TABLES`' 56 bytes (a label region); 6 the row (24
bytes, but at the start and the row's head). The cuts' own regions from 7.

Ghosts, as `Arith`'s (`Block.Arith.Cuts`): 17 the frame's base; 18 … 23 the regions' bases (23 the row); 24, 25 the
chunk's `Vec` and the `Op`; 26 `j`; 27 `32 t`; 36 the block's row count; 37 the chunk's buffer; 38 the row's `pc`,
then a site's index (RBX); 39 a `gpow` word's address; 40, 41 `TABLES`' buffers; 42, 43 `gpow`'s buffer and length;
44, 45 a product's words; 46, 47, 48 the height, `-32 t` and `min 32 (height - 32 t)`; 49 the trace rows' count; 50
a `TABLES[0]` index; 51 the row's offset in its chunk, over 8; 52, 53, 54 the program's buffer, `48 pc` and the
`Op`'s address; 55 `fp`; 56, 57, 58 the `Op`'s `o1`, `o2`, `o3`; 59 the memory's `Vec` of pages; 60 … 67 sites 1 …
8's values; 70 the pointer cell's low limb; 73, 74, 75 the local cell's limbs; 77, 78, 79 the pages' count, the
memory's `Vec` and the pages' buffer; 80, 81 the cells' pages; 83, 88 the cells' addresses `fp + o1`, `fp + o3`;
84, 85 the pages' words; 86, 87 the cells; 89 the second cell's page (or `0`); 90 the row's address; 91 the mode's
byte (stored at `15(%rsp)`).

The cuts (code indices):
- `hd` (67), the piece's start; `loopC` (132, `.LBB442_9`), a row's head; `rowC` (151) the row's load; `opC` (160)
  the `Op`'s tag check; `pgA` (173), `pgB` (193) the cells' pages' loads; `celA` (202), `celB` (210) the cells'
  loads; `tl` is the piece's end (732);
- per site `s`: `gC s` the load of `gpow[x]` (after `x < len`); `cC s` after the `Once` word read `0`; `iC s` after
  `OnceLock::initialize`'s return; `rC s` after `clmul`'s return; `loC s` the load of `TABLES[0][x]` (`x < 2^16`).
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Layout

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Witness.Closure0Closure23.code

/-- The trampoline's shape. -/
def shape : Shape :=
  ⟨.deref, FillJobDeref.frameSize, FillJobDeref.bufOff, FillJobDeref.keep, FillJobDeref.FrameAt, by decide,
    by decide⟩

/-! ## Shared parts -/

/-- The regions of every cut. -/
abbrev baseRs : List (Nat × Nat) := Block.baseRs 4176

/-- The ranges a cut past the start may have changed. -/
abbrev dirtyAll : List (Nat × Nat × Nat) := Block.dirtyAll 4176

/-- With the row. -/
def rowRs : List (Nat × Nat) := baseRs ++ [(23, 24)]

/-- The closure's words and `136(%rsp)`, the closure. -/
def baseW : List Write :=
  [⟨0, 144, 8, .ptr 1 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 4 0⟩, ⟨2, 0, 8, .ptr 3 0⟩]

/-- In the rows' loop: `192(%rsp)` the word holding `ctx`, `176(%rsp)` the rows, `96(%rsp)` `32 t`, `184(%rsp)` the
row count. -/
def loopW : List Write :=
  baseW ++ [⟨0, 200, 8, .ptr 2 0⟩, ⟨0, 184, 8, .ptr 4 0⟩, ⟨0, 104, 8, .var 27⟩, ⟨0, 192, 8, .var 36⟩]

/-- Past the `Op`'s tag check: `24(%rsp)` the row (ghost 90, region 6's base by `rowAl`). -/
def rowAW : List Write := loopW ++ [⟨0, 32, 8, .var 90⟩]

/-- Ghost 90 is the row's address. -/
def rowAl : List (Sym × Nat × Int) := [(.var 90, 6, 0)]

/-- Past the cells' pages: `o3` at `16(%rsp)`, the mode's byte at `15(%rsp)`. -/
def modeW : List Write := [⟨0, 24, 8, .var 58⟩, ⟨0, 23, 1, .var 91⟩]

/-- In a row's sites: the row, the mode's byte, the pointer cell's low limb at `232(%rsp)`, the local cell's limbs at
`224(%rsp)`, `216(%rsp)`, `208(%rsp)`. -/
def rowW : List Write :=
  rowAW ++ [⟨0, 23, 1, .var 91⟩, ⟨0, 240, 8, .var 70⟩, ⟨0, 232, 8, .var 73⟩, ⟨0, 224, 8, .var 74⟩,
    ⟨0, 216, 8, .var 75⟩]

/-- Before site `s`: sites 1 … 5's values at `80(%rsp)`, `72(%rsp)`, `64(%rsp)`, `56(%rsp)`, `16(%rsp)`; `o3` at
`16(%rsp)` until site 5's. -/
def doneW (s : Nat) : List Write :=
  (if 2 ≤ s then [⟨0, 88, 8, .var 60⟩] else []) ++ (if 3 ≤ s then [⟨0, 80, 8, .var 61⟩] else []) ++
    (if 4 ≤ s then [⟨0, 72, 8, .var 62⟩] else []) ++ (if 5 ≤ s then [⟨0, 64, 8, .var 63⟩] else []) ++
    (if 6 ≤ s then [⟨0, 24, 8, .var 64⟩] else [⟨0, 24, 8, .var 58⟩])

/-- In a row: RSP, `ctx` (R12), `j` (R13). -/
def rowR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .ptr 3 0), (.r13, .var 26)]

/-- Before site `s`: the later sites' indices `fp` (R15), `o1` (RBP), `o2` (R14); sites 6, 7, 8's values (R14, RBP,
R15). -/
def doneR (s : Nat) : List (Reg64 × Sym) :=
  (if s < 2 then [(.r15, .var 55)] else []) ++ (if s < 3 then [(.rbp, .var 56)] else []) ++
    (if s < 4 then [(.r14, .var 57)] else []) ++ (if 7 ≤ s then [(.r14, .var 65)] else []) ++
    (if 8 ≤ s then [(.rbp, .var 66)] else []) ++ (if 9 ≤ s then [(.r15, .var 67)] else [])

/-- `j < 32`. -/
def jB : List (Sym × Nat) := [(.var 26, 32)]

/-- Site `s`'s index: `pc` and the row's later fields (RBX, ghost 38), `fp`, `o1`, `o2`, `o3`. -/
def idxS : Nat → Sym
  | 2 => .var 55
  | 3 => .var 56
  | 4 => .var 57
  | 5 => .var 58
  | _ => .var 38

/-- Site `s`'s index's register at its `gpow[x]` load (`o3`'s in RDX). -/
def idxG : Nat → Reg64
  | 2 => .r15
  | 3 => .rbp
  | 4 => .r14
  | 5 => .rdx
  | _ => .rbx

/-- Site `s`'s index in its register past the `gpow` check: none at site 5 (`o3` at `16(%rsp)`). -/
def idxR (s : Nat) : List (Reg64 × Sym) := if s = 5 then [] else [(idxG s, idxS s)]

/-! ## The piece's start, a row's head, the row, its `Op` and cells -/

/-- **The start** (67): RAX and RDX the trace rows' count, RBX `32 t`; `200(%rsp)` and `96(%rsp)` `32 t`,
`32(%rsp)` the height, `40(%rsp)` `-32 t`, `48(%rsp)` `min 32 (height - 32 t)`. -/
def hd : Cut2 where
  i := 67
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 49), (.rdx, .var 49), (.rbx, .var 27)]
  words := baseW ++ [⟨0, 208, 8, .var 27⟩, ⟨0, 104, 8, .var 27⟩, ⟨0, 40, 8, .var 46⟩, ⟨0, 48, 8, .var 47⟩,
    ⟨0, 56, 8, .var 48⟩]
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4]

/-- `32 t + j`, the row's index. -/
abbrev rowIdx : Sym := .bin .add .W64 (.var 26) (.var 27)

/-- `i / 2^14`, the row's chunk. -/
abbrev chunkIdx : Sym := .bin .shr .W64 rowIdx (.lit 14)

/-- The chunk's `Vec`: the chunks' buffer plus `24 (i / 2^14)`. -/
def chunkA : Sym :=
  .bin .add .W64 (.load 4 8 8)
    (.bin .mul .W64 (.bin .add .W64 chunkIdx (.bin .mul .W64 chunkIdx (.lit 2))) (.lit 8))

/-- The row: the chunk's buffer (ghost 37) plus `8 · 3 (i mod 2^14)` (51). -/
def rowA : Sym := .bin .add .W64 (.var 37) (.bin .mul .W64 (.var 51) (.lit 8))

/-- **A row's head** (132): RDI the rows, R13 `j`; the row's chunk's `Vec` as region 6. -/
def loopC : Cut2 where
  i := 132
  rs := baseRs ++ [(24, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 4 0), (.r13, .var 26)]
  words := loopW
  aliases := [(chunkA, 6, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6]

/-- **The row's load** (151, `movl (%rcx,%rax,8), %ebx`): RCX the chunk's buffer (37), RAX `3 (i mod 2^14)` (51);
the chunk's `Vec` (region 6) and the row (7). -/
def rowC : Cut2 where
  i := 151
  rs := baseRs ++ [(24, 24), (23, 24)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 37), (.rax, .var 51), (.r12, .ptr 3 0), (.r13, .var 26)]
  words := loopW
  aliases := [(chunkA, 6, 0), (rowA, 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-- **The `Op`'s tag check** (160, `cmpb $3, (%rcx,%rdx)`): RBX the row's `pc` (38), RSI the row (90), RCX the
program's buffer (52), RDX `48 pc` (53), RAX the `Op` (54); the row (region 6), the `Op` (7), the memory's `Vec` of
pages (8). -/
def opC : Cut2 where
  i := 160
  rs := rowRs ++ [(25, 48), (59, 32)]
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 3 0), (.r13, .var 26), (.rbx, .var 38), (.rsi, .var 90),
    (.rcx, .var 52), (.rdx, .var 53), (.rax, .var 54)]
  words := loopW
  aliases := rowAl ++ [(.bin .add .W64 (.var 52) (.var 53), 7, 0), (.var 54, 7, 0), (.load 3 32 8, 8, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7, 8]

/-- The registers at the cells' pages' loads: the row's `pc` (RBX), the `Op` (RAX), `fp` (R15), `o1` (RBP), the
pages' count (RDX). -/
def pgR : List (Reg64 × Sym) :=
  rowR ++ [(.rbx, .var 38), (.rax, .var 54), (.r15, .var 55), (.rbp, .var 56), (.rdx, .var 77)]

/-- **The pointer cell's page's load** (173, `movq (%r8,%rdi,8), %rdi`): R8 the pages' buffer (79), RDI the page
(80), RSI `fp + o1` (83), RCX the memory's `Vec` of pages; the page's word as region 9. -/
def pgA : Cut2 where
  i := 173
  rs := rowRs ++ [(25, 48), (59, 32), (84, 8)]
  regs := pgR ++ [(.rsi, .var 83), (.rcx, .var 78), (.r8, .var 79), (.rdi, .var 80)]
  words := rowAW
  aliases := rowAl ++ [(.var 54, 7, 0), (.var 78, 8, 0),
    (.bin .add .W64 (.var 79) (.bin .mul .W64 (.var 80) (.lit 8)), 9, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9]

/-- **The local cell's page's load** (193, `movq (%rcx,%r8,8), %rcx`): RCX the pages' buffer (79), R8 the page
(81), RDI `fp + o3` (88), RSI the pointer cell (86); `o3` at `16(%rsp)`; the page's word as region 9. -/
def pgB : Cut2 where
  i := 193
  rs := rowRs ++ [(25, 48), (59, 32), (85, 8)]
  regs := pgR ++ [(.rsi, .var 86), (.rdi, .var 88), (.rcx, .var 79), (.r8, .var 81)]
  words := rowAW ++ [⟨0, 24, 8, .var 58⟩]
  aliases := rowAl ++ [(.var 54, 7, 0), (.bin .add .W64 (.var 79) (.bin .mul .W64 (.var 81) (.lit 8)), 9, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7, 8, 9]

/-- **The pointer cell's load** (202, `movq (%rsi), %rax`): RSI the cell (86, region 7), RCX the local cell's page
or `0` (89), RDI `fp + o3` (88), R14 `o2`; `o3` and the mode's byte stored. -/
def celA : Cut2 where
  i := 202
  rs := rowRs ++ [(86, 24)]
  regs := rowR ++ [(.rbx, .var 38), (.r15, .var 55), (.rbp, .var 56), (.r14, .var 57), (.rsi, .var 86),
    (.rcx, .var 89), (.rdi, .var 88)]
  words := rowAW ++ modeW
  aliases := rowAl ++ [(.var 86, 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-- **The local cell's load** (210, `movq (%rax), %rcx`): RAX the cell (87, region 7); the pointer cell's low limb. -/
def celB : Cut2 where
  i := 210
  ret := 706
  rs := rowRs ++ [(87, 24)]
  regs := rowR ++ [(.rbx, .var 38), (.r15, .var 55), (.rbp, .var 56), (.r14, .var 57), (.rax, .var 87)]
  words := rowAW ++ modeW ++ [⟨0, 240, 8, .var 70⟩]
  aliases := rowAl ++ [(.var 87, 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-! ## The sites -/

/-- Site `s`'s `gpow[x]` load. -/
def gI : Nat → Nat
  | 1 => 220 | 2 => 226 | 3 => 232 | 4 => 238 | 5 => 245 | 6 => 253 | 7 => 260 | 8 => 267 | _ => 95
/-- After site `s`'s `Once` word read `0`. -/
def cI : Nat → Nat
  | 1 => 278 | 2 => 316 | 3 => 354 | 4 => 392 | 5 => 431 | 6 => 526 | 7 => 573 | 8 => 620 | _ => 667
/-- After site `s`'s `OnceLock::initialize`. -/
def iI : Nat → Nat
  | 1 => 706 | 2 => 709 | 3 => 712 | 4 => 715 | 5 => 718 | 6 => 721 | 7 => 724 | 8 => 727 | _ => 730
/-- After site `s`'s `clmul`. -/
def rI : Nat → Nat
  | 1 => 294 | 2 => 332 | 3 => 370 | 4 => 408 | 5 => 448 | 6 => 542 | 7 => 589 | 8 => 636 | _ => 683
/-- Site `s`'s `TABLES[0][x]` load, `x < 2^16`. -/
def loI : Nat → Nat
  | 1 => 468 | 2 => 479 | 3 => 490 | 4 => 501 | 5 => 513 | 6 => 561 | 7 => 608 | 8 => 655 | _ => 702
/-- Its index's register. -/
def loR : Nat → Reg64
  | 2 => .r15 | 3 => .rbp | 4 => .r14 | _ => .rbx

/-- The directive after the call that a walk from site `s` reaches: the next site's `OnceLock::initialize`. -/
def retOf (s : Nat) : Nat := if s < 9 then iI (s + 1) else 0

/-- **Site `s`'s `gpow[x]` load**: `gpow`'s buffer in RCX (RAX at site 9), `gpow`'s length in RAX (sites 1 to 8);
the word as region 7. -/
def gC (s : Nat) : Cut2 where
  i := gI s
  ret := retOf s
  rs := rowRs ++ [(39, 8)]
  regs := rowR ++ doneR s ++ [(idxG s, idxS s)] ++
    (if s = 9 then [(.rax, .var 42)] else [(.rcx, .var 42), (.rax, .var 43)])
  words := rowW ++ doneW s
  aliases := rowAl ++ [(.bin .add .W64 (.var 42) (.bin .mul .W64 (idxS s) (.lit 8)), 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-- Site `s`'s `TABLES` indices: `x mod 2^16` and `x / 2^16`, as the walk computes them. -/
def bdOf (s : Nat) : List (Sym × Nat) :=
  [(.un (.zext .W16) .W32 (idxS s), 65536), (.bin .shr .W32 (.un .trunc .W32 (idxS s)) (.lit 16), 65536)]

/-- **After site `s`'s `Once` word read `0`**: `TABLES` built, its buffers as regions 7 and 8, born. -/
def cC (s : Nat) : Cut2 where
  i := cI s
  ret := rI s
  rs := rowRs ++ [(40, 524288), (41, 524288)]
  regs := rowR ++ doneR s ++ idxR s
  words := rowW ++ doneW s
  aliases := rowAl ++ [(.load 5 8 8, 7, 0), (.load 5 32 8, 8, 0)]
  bounds := jB ++ bdOf s
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7, 8]
  born := [7, 8]

/-- **After site `s`'s `OnceLock::initialize`**: `TABLES` built, its buffers not yet regions. -/
def iC (s : Nat) : Cut2 where
  i := iI s
  rs := rowRs
  regs := rowR ++ doneR s ++ idxR s
  words := rowW ++ doneW s
  aliases := rowAl
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6]

/-- **After site `s`'s `clmul`**: RAX and RDX the product's words. -/
def rC (s : Nat) : Cut2 where
  i := rI s
  ret := retOf s
  rs := rowRs
  regs := rowR ++ doneR s ++ [(.rax, .var 44), (.rdx, .var 45)]
  words := rowW ++ doneW s
  aliases := rowAl
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6]

/-- **Site `s`'s `TABLES[0][x]` load**, `x < 2^16` (ghost 50): `TABLES[0]` as region 7, born. -/
def loC (s : Nat) : Cut2 where
  i := loI s
  ret := retOf s
  rs := rowRs ++ [(40, 524288)]
  regs := rowR ++ (doneR s).filter (·.1 != loR s) ++ [(loR s, .var 50)]
  words := rowW ++ doneW s
  aliases := rowAl ++ [(.load 5 8 8, 7, 0)]
  bounds := jB ++ [(.var 50, 65536)]
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]
  born := [7]

/-- The walks' cuts: the row's head and parts, the sites' loads and `Once` reads, the piece's end, the calls of stop
entries. Site 9's `TABLES[0][x]` load shares `gpow[x]`'s (95): its walk runs through it (`loCuts 9`). -/
def cuts : List Nat :=
  [132, 151, 160, 173, 193, 202, 210] ++ (List.range 9).map (gI ·.succ) ++ (List.range 9).map (cI ·.succ) ++
    [732] ++ (List.range 9).map (loI ·.succ) ++ [842, 862, 874]

/-- The mode's flag `m`, as the walks compute it: `sete` of the mode's byte (ghost 91) against `m`, into a zeroed
register. -/
def flagS (m : Nat) : Sym :=
  .bin .merge .W8 (.lit 0)
    (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 91))) (.lit m)) (.lit 1) (.lit 0))

/-- A row's fifteen values as the walks store them, site 9's `v`: `g_at` of `pc`, `fp`, `o1`, `o2`, `o3`, the mode's
flags `Pc` and `Fp`, the pointer cell's low limb, the local cell's limbs, `g_at` of `r1`, `r2`, `r3`, then
`bytecode_read`'s. -/
def rowS (v : Sym) : List Sym :=
  [.var 60, .var 61, .var 62, .var 63, .var 64, flagS 1, flagS 2, .var 70, .var 73, .var 74, .var 75, .var 65,
    .var 66, .var 67, v]

/-- The calls of stop entries (`panic_fmt` for a tag not `DEREF`'s, `panic_bounds_check`). -/
def stopSites : List Nat := [842, 862, 874]

/-- The cuts of site `s`'s `TABLES[0][x]` walk. -/
def loCuts (s : Nat) : List Nat := if s = 9 then cuts.erase 95 else cuts

end

end ProverAsm.Layout.FillJob.Block.Deref
