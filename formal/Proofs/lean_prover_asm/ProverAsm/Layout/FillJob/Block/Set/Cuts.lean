module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Layout.FillJob.Pieces

/-!
# `SET`'s block closure: its cuts

The block closure of `SET`'s trampoline (`Closure0Closure22.code`, `FillPieces.setHd` = 65 to `setTl` = 434) as a
function entered with `fsz = 8` (`Block.Base`): region 0 is the trampoline's frame from RSP − 8, `2328 + 8` bytes, so
the frame slot `o(%rsp)` is offset `o + 8` of region 0.

The closure fills rows `j < count` of the block's buffer (`280(%rsp)`, column `c` at `280 + 256 c`), each row `32 t + j`
of the trace's `SET` rows: the row (`Srow`, 16 bytes, entry `i mod 2^14` of chunk `i / 2^14`), its instruction (the
program's `Op` at `pc`, 48 bytes, tag `2`), then five values `FillCtx::g_at x` (`pc`, `fp`, `o`, `r`,
`bytecode_read`: the sites `s = 1 … 5`), each `gpow[x]` if `x < gpow.len()`, else from `g_pow`'s `TABLES`: the
`Once` word read, `OnceLock::initialize` called if it is not `0`, then `TABLES[0][x]` for `x < 2^16`, else
`clmul(TABLES[0][x mod 2^16], TABLES[1][x / 2^16])` reduced inline.

The regions, every cut: 0 the frame; 1 the closure (16 bytes: the word holding `ctx`, the rows); 2 the word holding
`ctx`; 3 `ctx`'s 96 bytes; 4 the `SET` rows' `Rows` (32 bytes); 5 `TABLES`' 56 bytes (a label region); 6 the row (16
bytes, but at the start and the end). Read-only but the frame and, past the start, `TABLES` (`OnceLock::initialize` builds it). The cuts' own regions from 7.

Ghosts: 17 the frame's base; 18 … 23 the regions' bases (23 the row); 24, 25 the chunk's `Vec` and the `Op`;
26 `j`; 27 `32 t`; 28 `o`; 29, 30, 31 the immediate's limbs; 32 … 35 sites 1 … 4's values; 36 the block's row
count; 37 the row's address (R12; the chunk's buffer at `rowC`); 38 a site's index (RBX); 39 a `gpow` word's
address; 40, 41 `TABLES`' buffers; 42, 43 `gpow`'s buffer and length (RCX, RAX); 44, 45 a product's words;
46, 47, 48 the height, `-32 t` and `min 32 (height - 32 t)`; 49 the trace rows' count; 50 a `TABLES[0]` index;
51 the row's offset in its chunk; 52, 53, 54 the program's buffer, `48 pc` and the `Op`'s address.

A region a cut adds is an address the edge into it computes from the regions it has: the chunk's `Vec` from the
`Rows` (`loopC`), the row from the chunk's `Vec` (`rowC`), the `Op` from the row's `pc` (`opC`), so the row's
head carries neither the row nor its `Op`.

The cuts (code indices):
- `hd` (65), the piece's start; `loopC` (112, `.LBB448_9`), a row's head; `rowC` (131) the row's load; `opC` (140)
  the `Op`'s tag check; `tl` is the piece's end (434);
- per site `s`: `gC s` the load of `gpow[x]` (after `x < len`); `cC s` after the `Once` word read `0`; `iC s` after
  `OnceLock::initialize`'s return; `rC s` after `clmul`'s return; `loC s` the load of `TABLES[0][x]` (`x < 2^16`).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The trampoline's code. -/
abbrev code : List Directive := ProverX64V3Clmul.Witness.Closure0Closure22.code

/-- `g_pow`'s `TABLES`. -/
def tLabel : Label := "_RNvNvNtCsd8h9mZOP97a_3isa7program5g_pow6TABLES"

/-! ## Shared parts -/

/-- The regions of every cut. -/
def baseRs : List (Nat × Nat) := [(17, 2336), (18, 16), (19, 8), (20, 96), (21, 32), (22, 56)]

/-- The ranges a cut past the start may have changed: the frame region and `TABLES`' 56 bytes (built by
`OnceLock::initialize`). -/
def dirtyAll : List (Nat × Nat × Nat) := [(0, 0, 2336), (5, 0, 56)]

/-- With the row. -/
def rowRs : List (Nat × Nat) := baseRs ++ [(23, 16)]

/-- The closure's words and `104(%rsp)`, the closure. -/
def baseW : List Write :=
  [⟨0, 112, 8, .ptr 1 0⟩, ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 4 0⟩, ⟨2, 0, 8, .ptr 3 0⟩]

/-- In the rows' loop: `160(%rsp)` the word holding `ctx`, `144(%rsp)` the rows, `64(%rsp)` `32 t`, `152(%rsp)` the
row count. -/
def loopW : List Write :=
  baseW ++ [⟨0, 168, 8, .ptr 2 0⟩, ⟨0, 152, 8, .ptr 4 0⟩, ⟨0, 72, 8, .var 27⟩, ⟨0, 160, 8, .var 36⟩]

/-- In a row: and the immediate's limbs at `48(%rsp)`, `184(%rsp)`, `176(%rsp)`. -/
def rowW : List Write := loopW ++ [⟨0, 56, 8, .var 29⟩, ⟨0, 192, 8, .var 30⟩, ⟨0, 184, 8, .var 31⟩]

/-- Before site `s`: sites 1 and 2's values at `40(%rsp)` and `32(%rsp)`. -/
def doneW (s : Nat) : List Write :=
  (if 2 ≤ s then [⟨0, 48, 8, .var 32⟩] else []) ++ (if 3 ≤ s then [⟨0, 40, 8, .var 33⟩] else [])

/-- In a row: RSP, the row (R12, ghost 37, region 6's base by `rowAl`), `ctx` (RBP), `j` (R13). -/
def rowR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .var 37), (.rbp, .ptr 3 0), (.r13, .var 26)]

/-- Ghost 37, R12, is the row's address. -/
def rowAl : List (Sym × Nat × Int) := [(.var 37, 6, 0)]

/-- Before site `s`: `o`, then site 3's value (R14); site 4's value (R15). -/
def doneR (s : Nat) : List (Reg64 × Sym) :=
  [(.r14, if s ≤ 3 then .var 28 else .var 34)] ++ (if 5 ≤ s then [(.r15, .var 35)] else [])

/-- `j < 32`. -/
def jB : List (Sym × Nat) := [(.var 26, 32)]

/-- Site `s`'s index as loaded: the row's `pc`, `fp`, `r`, `bytecode_read`, or `o` (site 3). -/
def idxL : Nat → Sym
  | 1 => .load 6 0 4
  | 2 => .load 6 4 4
  | 3 => .var 28
  | 4 => .load 6 8 4
  | _ => .load 6 12 4

/-- Site `s`'s index's register and its value: RBX ghost 38 (the facts tie it to `idxL s`), or R14 `o` (site 3). -/
def idxOf : Nat → Reg64 × Sym
  | 3 => (.r14, .var 28)
  | _ => (.rbx, .var 38)

/-! ## The piece's start and a row's head -/

/-- **The start** (65): RAX and RDX the trace rows' count, RBX `32 t`; `168(%rsp)` and `64(%rsp)` `32 t`,
`8(%rsp)` the height, `16(%rsp)` `-32 t`, `24(%rsp)` `min 32 (height - 32 t)`. -/
def hd : Cut2 where
  i := 65
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 49), (.rdx, .var 49), (.rbx, .var 27)]
  words := baseW ++ [⟨0, 176, 8, .var 27⟩, ⟨0, 72, 8, .var 27⟩, ⟨0, 16, 8, .var 46⟩, ⟨0, 24, 8, .var 47⟩,
    ⟨0, 32, 8, .var 48⟩]
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4]

/-- `32 t + j`, the row's index. -/
abbrev rowIdx : Sym := .bin .add .W64 (.var 26) (.var 27)

/-- `i / 2^14`, the row's chunk. -/
abbrev chunkIdx : Sym := .bin .shr .W64 rowIdx (.lit 14)

/-- Row `i`'s chunk's `Vec`: the chunks' buffer plus `24 (i / 2^14)` (`16(%rcx,%rdx,8)` with RDX
`3 (i / 2^14)`). -/
def chunkOf (i : Sym) : Sym :=
  .bin .add .W64 (.load 4 8 8)
    (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 i (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 i (.lit 14)) (.lit 2)))
      (.lit 8))

/-- The row's chunk's `Vec`. -/
def chunkA : Sym := chunkOf rowIdx

/-- **A row's head** (112): RDI the rows, R13 `j`; the row's chunk's `Vec` as region 6. -/
def loopC : Cut2 where
  i := 112
  rs := baseRs ++ [(24, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 4 0), (.r13, .var 26)]
  words := loopW
  aliases := [(chunkA, 6, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6]

/-- **The row's load** (131, `movl (%r12,%rax), %ebx`): R12 the chunk's buffer (ghost 37), RAX the row's offset in
it `16 (i mod 2^14)` (51); the chunk's `Vec` (region 6) and the row (7). -/
def rowC : Cut2 where
  i := 131
  rs := baseRs ++ [(24, 24), (23, 16)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 37), (.rax, .var 51), (.rbp, .ptr 3 0), (.r13, .var 26)]
  words := loopW
  aliases := [(chunkA, 6, 0), (.bin .add .W64 (.var 37) (.var 51), 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-- **The `Op`'s tag check** (140, `cmpb $2, (%rcx,%rdx)`): R12 the row (ghost 37), RBX its `pc` (38), RCX the
program's buffer (52), RDX `48 pc` (53), RAX the `Op` (54); the row (region 6) and the `Op` (7). -/
def opC : Cut2 where
  i := 140
  ret := 420
  rs := rowRs ++ [(25, 48)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 37), (.rbp, .ptr 3 0), (.r13, .var 26), (.rbx, .var 38),
    (.rcx, .var 52), (.rdx, .var 53), (.rax, .var 54)]
  words := loopW
  aliases := [(.var 37, 6, 0), (.bin .add .W64 (.var 52) (.var 53), 7, 0), (.var 54, 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-! ## The sites -/

/-- Site `s`'s `gpow[x]` load. -/
def gI : Nat → Nat | 1 => 153 | 2 => 160 | 3 => 166 | 4 => 172 | _ => 93
/-- After site `s`'s `Once` word read `0`. -/
def cI : Nat → Nat | 1 => 182 | 2 => 221 | 3 => 259 | 4 => 297 | _ => 381
/-- After site `s`'s `OnceLock::initialize`. -/
def iI : Nat → Nat | 1 => 420 | 2 => 423 | 3 => 426 | 4 => 429 | _ => 432
/-- After site `s`'s `clmul`. -/
def rI : Nat → Nat | 1 => 198 | 2 => 237 | 3 => 275 | 4 => 313 | _ => 397
/-- Site `s`'s `TABLES[0][x]` load, `x < 2^16`. -/
def loI : Nat → Nat | 1 => 336 | 2 => 348 | 3 => 359 | 4 => 370 | _ => 416
/-- Its index's register. -/
def loR : Nat → Reg64 | 3 => .r14 | _ => .rbx

/-- **Site `s`'s `gpow[x]` load**: `gpow`'s buffer in RCX (RAX at site 5), `gpow`'s length in RAX (sites 1 to 4);
the word as region 7. -/
def gC (s : Nat) : Cut2 where
  i := gI s
  ret := iI (s + 1)
  rs := rowRs ++ [(39, 8)]
  regs := rowR ++ doneR s ++ [idxOf s] ++
    (if s = 5 then [(.rax, .var 42)] else [(.rcx, .var 42), (.rax, .var 43)])
  words := rowW ++ doneW s
  aliases := rowAl ++ [(.bin .add .W64 (.var 42) (.bin .mul .W64 (idxOf s).2 (.lit 8)), 7, 0)]
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]

/-- Site `s`'s `TABLES[0]` index `x mod 2^16`, as the walk computes it. -/
def loIx (s : Nat) : Sym := .un (.zext .W16) .W32 (idxOf s).2

/-- Site `s`'s `TABLES[1]` index `x / 2^16`, as the walk computes it. -/
def hiIx (s : Nat) : Sym := .bin .shr .W32 (.un .trunc .W32 (idxOf s).2) (.lit 16)

/-- Site `s`'s `TABLES` indices. -/
def bdOf (s : Nat) : List (Sym × Nat) := [(loIx s, 65536), (hiIx s, 65536)]

/-- `TABLES` built, at directive `i` of site `s`: its buffers as regions 7 and 8, born. -/
def tablesC (s i : Nat) : Cut2 where
  i := i
  ret := rI s
  rs := rowRs ++ [(40, 524288), (41, 524288)]
  regs := rowR ++ doneR s ++ [idxOf s]
  words := rowW ++ doneW s
  aliases := rowAl ++ [(.load 5 8 8, 7, 0), (.load 5 32 8, 8, 0)]
  bounds := jB ++ bdOf s
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7, 8]
  born := [7, 8]

/-- **After site `s`'s `Once` word read `0`.** -/
def cC (s : Nat) : Cut2 := tablesC s (cI s)

/-- **After site `s`'s `OnceLock::initialize`**: `TABLES` built, its buffers not yet regions (the edge to `cC s`
adds them). -/
def iC (s : Nat) : Cut2 where
  i := iI s
  rs := rowRs
  regs := rowR ++ doneR s ++ [idxOf s]
  words := rowW ++ doneW s
  aliases := rowAl
  bounds := jB
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6]

/-- **After site `s`'s `clmul`**: RAX and RDX the product's words. -/
def rC (s : Nat) : Cut2 where
  i := rI s
  ret := iI (s + 1)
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
  ret := iI (s + 1)
  rs := rowRs ++ [(40, 524288)]
  regs := rowR ++ (doneR s).filter (·.1 != loR s) ++ [(loR s, .var 50)]
  words := rowW ++ doneW s
  aliases := rowAl ++ [(.load 5 8 8, 7, 0)]
  bounds := jB ++ [(.var 50, 65536)]
  dirty := dirtyAll
  labels := [(tLabel, 5)]
  ro := [1, 2, 3, 4, 6, 7]
  born := [7]

/-- A row's eight values as the walks store them, site 5's `v`: `g_at` of `pc`, `fp`, `o`, the immediate's limbs,
`g_at` of `r` and `bytecode_read`. -/
def rowS (v : Sym) : List Sym := [.var 32, .var 33, .var 34, .var 29, .var 30, .var 31, .var 35, v]

/-- The walks' cuts: the row's head, the row's and the `Op`'s loads, the sites' loads and `Once` reads, the
piece's end, the calls of stop entries. Site 5's `TABLES[0][x]`
load shares `gpow[x]`'s (93): its walk runs through it (`loCuts 5`). -/
def cuts : List Nat :=
  [112, 131, 140, 153, 160, 166, 172, 93, 182, 221, 259, 297, 381, 434, 336, 348, 359, 370, 416, 544, 564, 572]

/-- The calls of stop entries (`panic_fmt` for a tag not `SET`'s, `panic_bounds_check`): cuts of the walks, since
their return addresses are not the cuts' `ret`. -/
def stopSites : List Nat := [544, 564, 572]

/-- The cuts of site `s`'s `TABLES[0][x]` walk. -/
def loCuts (s : Nat) : List Nat := if s = 5 then cuts.erase 93 else cuts

end

end ProverAsm.Layout.FillJob.Block.Set
