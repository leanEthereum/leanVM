module

public import ProverAsm.Bus.X64.Products.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `E`, from `f` to the layers' loop

From `f` (directive 10) the code computes `D` (the values' length's `log2_ceil`, `120(%rsp)`),
asserts each tree's values fit `2^D` (else `.LBB384_1103`, directive 9040, a panic), then clones
the three `Leaves`' `ones` (`Vec<(usize, usize)>`, 16 bytes an element): per clone `malloc(16 n)`
(its failure `.LBB384_1110`, `_1111`, `_1112`: directives 9095, 9098, 9101), a loop of 128 bytes
(eight runs) a turn, a loop of 16 bytes for the rest. An empty `ones` keeps the dangling `8`.
Then `__tls_get_addr` for `IN_TASK`, and the layers' loop (`bl`, `.LBB384_35`, directive 310) over
the three trees.

Each clone (`Clone`): the cut after `malloc` (`pmC`), the 128-byte loop's body (`vC`: its source
and destination turn, regions 24 and 25, 128 bytes each), the 16-byte loop's head (`tC`) and body
(`bC`: regions 24 and 25, 16 bytes each). Between the clones the joins `j0`, `j1`, `j2`; after
`__tls_get_addr`, `tl`.

Ghosts (beyond `Cuts`'): 26 `D`; 28, 38, 39 the clones' blocks (`8` when empty); in a clone's
128-byte loop 29 the runs it copies, 30 the turn's offset plus 64, 31 the runs left; in its
16-byte loop 34, 35 the source and destination, 36 the runs left, 37 the source's end; 32 to 35
also the regions' bases; 40 `__tls_get_addr`'s result; 420 to 422 the `ones`' lengths, 423 the values' length, 424 to 426 the `ones`'
addresses (loaded from the `Leaves`; a cut's values hold no load).

The local area's words (region 8, offsets of `(%rsp)`): `ps` at 64, the values' length at 328,
`D` at 120, the `Leaves` at 32, the result at 2912; the clones' lengths and blocks at 1208 and 1720,
1200 and 480, 2304 and 632; the clones' `Vec`s at 672, 696 (the layers' loop's scratch later).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A cut from `f` on: the frame, the `Leaves`, the GOT slots, the local area and the return slot
(`f`'s), the constants (`constRs`, regions 10 to 23), then the regions `rs` (from 24); dirty the
frame and the ranges `dirty` (a region's writable bytes, such as a dispatch's). -/
def cut2 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := []) : Cut2 where
  i := i
  ret := ret
  rs := baseRs ++ constRs ++ rs
  regs := (.rsp, .ptr 8 0) :: (.rbp, .ptr 0 40) :: regs
  words := pushW ++ gotW ++ constW 10 ++ words
  labels := labs ++ constLabs 10
  aliases := (.ptr 8 (-8), 9, 0) :: al
  bounds := alignB ++ constAl 10
  ro := roRs ++ constRo 10 ++ ro
  born := [8, 9] ++ born
  dirty := (0, 0, 48) :: dirty

/-- `IN_TASK`'s address: ghost 41 (ghost 40 plus its `@DTPOFF` at `bl`). -/
abbrev taskG : Nat := 41

/-- **A cut from `bl` on**: `cut2` with `IN_TASK`'s byte the shared region 24 (ghost 41, one byte,
writable: a dispatch sets it and clears it), its address the word at `72(%rsp)` (`.ptr 24 0`, so a
load of it is the region's pointer), the byte `task` (`0` outside a dispatch). A cut's own regions
follow, from 25 (`own`). -/
def cut3 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := []) (task : Sym := .lit 0) : Cut2 :=
  cut2 i regs (⟨8, 72, 8, .ptr 24 0⟩ :: ⟨24, 0, 1, task⟩ :: words) ((taskG, 1) :: rs) al ro born ret
    ((24, 0, 1) :: dirty)

/-- A cut's own region `k`, after the shared ones (the frame, the `Leaves`, the GOT slots, the
local area, the return slot, the constants, from `bl` on `IN_TASK`'s byte). -/
abbrev own (k : Nat) : Nat := 25 + k

namespace E

/-- `D`: `log2_ceil` of the values' length (`16(%rsi)`). -/
def dS : Sym := .ite (.not (.cmp .ult .W64 (.load 1 16 8) (.lit 2)))
  (.bin .sub .W64 (.lit 64) (.un .clz .W64 (.bin .add .W64 (.load 1 16 8) (.lit 18446744073709551615))))
  (.lit 0)

/-- Tree `t`'s `ones`: its length and its address, as `Leaves` holds them (the edges' values of
ghosts 420 to 422 and 424 to 426: a cut cannot hold a load, `tsub`). -/
def onesLen (t : Nat) : Sym := .load 1 (88 + 96 * t) 8
def onesPtr (t : Nat) : Sym := .load 1 (80 + 96 * t) 8

/-- The values' length (the edges' value of ghost 423). -/
def valsLen : Sym := .load 1 16 8

/-- The `ones`' lengths: ghosts 420 to 422. -/
def n0 : Sym := .var 420
def n1 : Sym := .var 421
def n2 : Sym := .var 422

def shl4 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)

/-- The words from `f` on: `ps`, the values' length, `D`, the `Leaves`, the second clone's block
`b1` (`8` until it is allocated). -/
def locW (b1 : Sym) : List Write :=
  [⟨8, 64, 8, .var 3⟩, ⟨8, 328, 8, .var 423⟩, ⟨8, 120, 8, .var 26⟩, ⟨8, 32, 8, .ptr 1 0⟩,
    ⟨8, 480, 8, b1⟩]

/-- The first clone's length. -/
def wC0 : List Write := [⟨8, 1208, 8, n0⟩]

/-- After the first clone: the result, its `Vec`, the second's length. -/
def wV0 : List Write := [⟨8, 2912, 8, .var 5⟩, ⟨8, 672, 8, n0⟩, ⟨8, 680, 8, .var 28⟩, ⟨8, 688, 8, n0⟩,
  ⟨8, 1200, 8, n1⟩]

/-- After the second clone: its `Vec`, the first's block, the third's length. -/
def wV1 : List Write := [⟨8, 696, 8, n1⟩, ⟨8, 704, 8, .var 38⟩, ⟨8, 712, 8, n1⟩, ⟨8, 1720, 8, .var 28⟩,
  ⟨8, 2304, 8, n2⟩]

/-- After the third clone. -/
def wC2 : List Write := locW (.var 38) ++ wC0 ++ wV0 ++ wV1 ++ [⟨8, 632, 8, .var 39⟩]

/-- A clone: the cuts after `malloc` (`pm`) and at the 128-byte loop (`v`, the 16-byte loop's head
18 directives on, its body 21); the length `len` (in `lenR`) and source `src`; the block's ghost
`blk`, in R9 (and R10) through the loops when `inRegs`, else in its slot; the other live registers
`keep`; the words before and after the block is stored. -/
structure Clone where
  pm : Nat
  v : Nat
  len : Sym
  src : Sym
  lenR : Reg64
  blk : Nat
  keep : List (Reg64 × Sym)
  before : List Write
  after : List Write
  inRegs : Bool

/-- After `malloc`: RAX the block. -/
def Clone.pmC (c : Clone) : Cut2 :=
  cut2 c.pm ((.rax, .var c.blk) :: (c.lenR, c.len) :: (.r14, c.src) :: (.rbx, shl4 c.len) :: c.keep)
    c.before

/-- The 128-byte loop's body: RDX the runs it copies (29), RDI the turn's offset plus 64 (30), R8
the runs left (31); the turn's source (region 24, read-only) and destination (region 25, born). -/
def Clone.vC (c : Clone) : Cut2 :=
  cut2 c.v ([(c.lenR, c.len), (.rbx, shl4 c.len), (.rdx, .var 29), (.rdi, .var 30), (.r8, .var 31),
      (.r9, .var c.blk), (.r14, c.src), (.rsi, .bin .add .W64 (shl4 (.var 29)) c.src),
      (.rax, .bin .sub .W64 c.len (.var 29)), (.rcx, shl4 c.len)] ++
      (if c.inRegs then [(.r10, .var c.blk)] else []) ++ c.keep) c.after
    (rs := [(32, 128), (33, 128)])
    (al := [(.bin .add .W64 c.src (.var 30), 24, 64), (.bin .add .W64 (.var c.blk) (.var 30), 25, 64)])
    (ro := [24]) (born := [24, 25])

/-- The 16-byte loop's head: RSI, RCX the source and destination (34, 35), RAX the runs left (36),
R14 the source's end (37). -/
def Clone.tC (c : Clone) : Cut2 :=
  cut2 (c.v + 18) ([(c.lenR, c.len), (.rbx, shl4 c.len), (.rsi, .var 34), (.rcx, .var 35),
      (.rax, .var 36), (.r14, .var 37)] ++ (if c.inRegs then [(.r9, .var c.blk)] else []) ++ c.keep)
    c.after

/-- The 16-byte loop's body: the run (region 24, read-only) and its destination (region 25, born). -/
def Clone.bC (c : Clone) : Cut2 :=
  cut2 (c.v + 21) ([(c.lenR, c.len), (.rbx, shl4 c.len), (.rsi, .ptr 24 0), (.rcx, .ptr 25 0),
      (.rax, .var 36), (.r14, .var 37)] ++ (if c.inRegs then [(.r9, .var c.blk)] else []) ++ c.keep)
    c.after (rs := [(34, 16), (35, 16)]) (ro := [24]) (born := [24, 25])

/-- The first tree's `ones`. -/
def c0 : Clone := ⟨49, 81, n0, .var 424, .r15, 28, [(.r12, .var 5), (.r13, .ptr 1 0)],
  locW (.lit 8) ++ wC0, locW (.lit 8) ++ wC0, true⟩

/-- The second's. -/
def c1 : Clone := ⟨126, 158, n1, .var 425, .r12, 38, [(.r15, .var 28), (.r13, .ptr 1 0)],
  locW (.lit 8) ++ wC0 ++ wV0, locW (.var 38) ++ wC0 ++ wV0, false⟩

/-- The third's. -/
def c2 : Clone := ⟨204, 240, n2, .var 426, .r15, 39, [(.r12, n1), (.r13, .ptr 1 0)],
  locW (.var 38) ++ wC0 ++ wV0 ++ wV1, wC2, false⟩

/-- After the first clone (`.LBB384_13`): RAX its length, R15 its block. -/
def j0 : Cut2 :=
  cut2 111 [(.r12, .var 5), (.r13, .ptr 1 0), (.rax, n0), (.r15, .var 28)] (locW (.lit 8) ++ wC0) (ret := 126)

/-- After the second (`.LBB384_23`). -/
def j1 : Cut2 := cut2 187 [(.r12, n1), (.r13, .ptr 1 0), (.r15, .var 28)] (locW (.var 38) ++ wC0 ++ wV0) (ret := 204)

/-- After the third (`.LBB384_33`); `__tls_get_addr` returns to 279. -/
def j2 : Cut2 := cut2 267 [(.r13, .ptr 1 0)] wC2 (ret := 279)

/-- `24 (D + 1)`, the layers' `Vec`'s bytes, as the code computes it. -/
def d24 : Sym := .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 8))
  (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 8)) (.lit 2))

/-- The words `j2` stores before `__tls_get_addr`. -/
def wT : List Write :=
  [⟨8, 2608, 8, .lit 384307168202282326⟩, ⟨8, 2208, 8, .bin .add .W64 (.var 26) (.lit 1)⟩, ⟨8, 608, 8, d24⟩]

/-- After `__tls_get_addr`: RAX its result (40), RBX `D`. -/
def tl : Cut2 :=
  cut2 279 [(.rax, .var 40), (.rbx, .var 26), (.r13, .ptr 1 0), (.r15, .lit 576460752303423488)] (wC2 ++ wT)

/-- `IN_TASK`'s `@DTPOFF`. -/
def dtp : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- The layers' loop's words: the tree (`0` at `E`'s exit), `D`'s masks and multiples (`IN_TASK`'s
address at 72 is `cut3`'s). -/
def wL : List Write :=
  [⟨8, 128, 8, .lit 0⟩, ⟨8, 576, 8, .bin .add .W64 (.var 26) (.bin .mul .W64 (.var 26) (.lit 2))⟩,
    ⟨8, 288, 8, .un .neg .W64 (.bin .and .W64 (.var 26) (.lit 18446744073709551612))⟩,
    ⟨8, 280, 8, .bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 124)⟩,
    ⟨8, 600, 8, .bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 112)⟩]

/-- The words the layers' loop keeps: those of `E` but the clones' `Vec`s at 672 and 696 (its
scratch, the layers it built). -/
def wB : List Write :=
  locW (.var 38) ++ wC0 ++ [⟨8, 2912, 8, .var 5⟩, ⟨8, 1200, 8, n1⟩, ⟨8, 1720, 8, .var 28⟩,
    ⟨8, 2304, 8, n2⟩, ⟨8, 632, 8, .var 39⟩] ++ wT ++ wL

/-- `E`'s walks' stops: its cuts, `bl`, and the calls of stop entries (`panic_fmt` at 9044,
`handle_error` at 9106): a walk runs through a panic (`.LBB384_1103`, `.LBB384_1110` to `_1112`) to
the call, whose return address is not its cut's, so the call is a stop of its own (`stop_call`). -/
def stops : List Nat :=
  [49, 81, 99, 102, 111, 126, 158, 176, 179, 187, 204, 240, 258, 261, 267, 279, 310, 9044, 9106]

end E

open E in
/-- **The layers' loop's head** (`.LBB384_35`, directive 310) for the first tree, `E`'s exit: the
tree `0` (at `128(%rsp)`), RAX `96 · 0`. `BL` unrolls the three trees, each with its own head. -/
def bl : Cut2 :=
  cut3 310 [(.rax, .lit 0), (.r15, .lit 576460752303423488)] wB (ret := 339)

end

end ProverAsm.Bus.X64.Products
