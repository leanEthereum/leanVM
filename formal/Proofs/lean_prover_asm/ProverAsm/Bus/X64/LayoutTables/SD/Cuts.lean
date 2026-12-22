module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public meta import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived

/-!
# `Flushes::state_derived`'s cuts

`state_derived(self, pc, fp, npc, nfp)` of the pinned assembly (`FlushesStateDerived.code`, 199 directives):
the push row's buffer, `malloc(72)` (block 1), its first form `constant(SEP_STATE)`'s leaf, `malloc(544)`
(block 2), with `npc` and `nfp` moved after it; the pull row's buffer (block 3) and its three forms, the
constant's leaf (block 4) and `col(pc, 0)`'s and `col(fp, 0)`'s keys (blocks 5, 7) and leaves (blocks 6,
8); then `Flushes::pair(self, &push, &pull)`. A null `malloc` ends at `handle_alloc_error`; the landing pads
after the calls (`.LFlushesStateDerived_23` on) are reached only by unwinding, which no walk takes.

The frame (region 0) is the six pushes, 72 bytes of locals and the callees' return slot: 128 bytes below
the return address. The pull row's `Vec` is at the frame's offset 8, its constant's `Form` at 32, the push
row's `Vec` at 56. Region 1 is the `Flushes` (RDI, 48 bytes), which only `pair` writes; regions 2 and 3
the moved forms' 24 bytes (RCX, R8); regions 4, 5, 6 read-only label regions: `malloc`'s GOT slot,
`E::ONE`, `.LCPI1181_0` (32-byte aligned). Block `i` is region `6 + i` (base ghost `20 + i`), born.

The cuts: `entry` (0), and after each `malloc` its return (`post i`, at 15, 20, 45, 50, 64, 70, 85, 91) and
the test of its result (`blk i`, at 17, 22, 47, 52, 66, 72, 87, 93); `retp` (119), after `pair`.

Ghosts: 3, 4, 5 the entry's RDX (`fp`), RSI (`pc`), RDI; 18, 19, 20 the label regions' addresses; 21 to
28 the blocks; 29 to 34 the moved forms' words.
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.FlushesStateDerived

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [15, 17, 20, 22, 45, 47, 50, 52, 64, 66, 70, 72, 85, 87, 91, 93, 119]

/-- `Flushes::state_derived`'s constant. -/
abbrev lcpi : Label := ".LCPI1181_0"

/-- The label regions: `malloc`'s GOT slot, `E::ONE`, `.LCPI1181_0`. -/
def labs : List (Label × Nat) := gotLabs ["malloc"] ++ [(oneLabel, 24), (lcpi, 32)]

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 3 ["malloc"] ++
    [⟨5, 0, 8, .lit 1⟩, ⟨5, 8, 8, .lit 0⟩, ⟨5, 16, 8, .lit 0⟩,
      ⟨6, 0, 8, .lit 0⟩, ⟨6, 8, 8, .lit 0⟩, ⟨6, 16, 8, .lit 8⟩, ⟨6, 24, 8, .lit 0⟩]

/-- The entry: the frame, the `Flushes`, the moved forms, the label regions; `malloc` returns to 15. -/
def entry : Cut2 := Cut2.entry 128 [(5, 48), (2, 24), (8, 24)] labs labW 15 [4, 5, 6]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 7⟩, ⟨0, 112, 8, .var 15⟩, ⟨0, 104, 8, .var 14⟩,
    ⟨0, 96, 8, .var 13⟩, ⟨0, 88, 8, .var 12⟩, ⟨0, 80, 8, .var 1⟩]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 4), (oneLabel, 5), (lcpi, 6)]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 136), (5, 48), (2, 24), (8, 24), (18, 8), (19, 24), (20, 32)]

/-- The blocks, region `7 + i` for `i < 8`: base ghost and bytes. -/
def blks : List (Nat × Nat) := [(21, 72), (22, 544), (23, 72), (24, 544), (25, 8), (26, 544), (27, 8), (28, 544)]

/-- The regions with the first `i` blocks. -/
def rsI (i : Nat) : List (Nat × Nat) := rs0 ++ blks.take i

/-- The block ghosts allocated before cut `i`, newest first (`Allocd`'s list). -/
def bsI (i : Nat) : List (Nat × Nat) := (blks.take i).reverse

/-- The 32-byte alignment of `.LCPI1181_0`, which `vmovaps` reads. -/
def lcpiAligned : List (Sym × Nat) := [alignFactAt 6 0 32]

/-- A cut with the first `i` blocks: the frame, the blocks dirty, the label regions. -/
def mk (pc i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bounds : List (Sym × Nat) := []) :
    Cut2 where
  i := pc
  rs := rsI i
  regs := regs
  bounds := bounds
  words := pushW ++ labW ++ words
  dirty := (0, 0, 128) :: (List.range i).map fun j => (7 + j, 0, (blks.getD j (0, 0)).2)
  born := (List.range i).map (7 + ·)
  labels := labsAt
  ro := [4, 5, 6]
  ret := ret

/-- A `constant` leaf's words in region `r`: parent `0`, the empty key (capacity `0`, pointer `8`, length `0`),
the value `E::ONE`, the length `1`. -/
def constLeafW (r : Nat) : List Write :=
  [⟨r, 0, 8, .lit 0⟩, ⟨r, 8, 8, .lit 0⟩, ⟨r, 16, 8, .lit 8⟩, ⟨r, 24, 8, .lit 0⟩, ⟨r, 272, 8, .lit 1⟩,
    ⟨r, 280, 8, .lit 0⟩, ⟨r, 288, 8, .lit 0⟩, ⟨r, 538, 2, .lit 1⟩]

/-- A `col(_, 0)` leaf's words in region `r`, its key's buffer region `key`: parent `0`, the key (capacity
`1`, length `1`), the value `gpow(0) = E::ONE`, the length `1`. -/
def colLeafW (r key : Nat) : List Write :=
  [⟨r, 0, 8, .lit 0⟩, ⟨r, 8, 8, .lit 1⟩, ⟨r, 16, 8, .ptr key 0⟩, ⟨r, 24, 8, .lit 1⟩, ⟨r, 272, 8, .lit 1⟩,
    ⟨r, 280, 8, .lit 0⟩, ⟨r, 288, 8, .lit 0⟩, ⟨r, 538, 2, .lit 1⟩]

/-- A one-entry `Form`'s 24 bytes at offset `o` of region `r`: the root (the leaf, region `leaf`), height
`0`, length `1`. -/
def formW (r o leaf : Nat) : List Write := [⟨r, o, 8, .ptr leaf 0⟩, ⟨r, o + 8, 8, .lit 0⟩, ⟨r, o + 16, 8, .lit 1⟩]

/-- A row's `Vec<Form>` at offset `o` of region `r`: capacity `3`, the buffer (region `buf`), length `3`. -/
def vecW (r o buf : Nat) : List Write := [⟨r, o, 8, .lit 3⟩, ⟨r, o + 8, 8, .ptr buf 0⟩, ⟨r, o + 16, 8, .lit 3⟩]

/-- The push row: its buffer (block 1) holds the constant's `Form` (leaf block 2), then `npc`'s and `nfp`'s
24 bytes (ghosts 29 to 34); the constant's leaf; the row's `Vec` at the frame's offset 56. -/
def pushRowW : List Write :=
  formW 7 0 8 ++ [⟨7, 24, 8, .var 29⟩, ⟨7, 32, 8, .var 30⟩, ⟨7, 40, 8, .var 31⟩, ⟨7, 48, 8, .var 32⟩,
    ⟨7, 56, 8, .var 33⟩, ⟨7, 64, 8, .var 34⟩] ++ constLeafW 8 ++ vecW 0 56 7

/-- The pull row's constant: its leaf (block 4) and `Form` at the frame's offset 32. -/
def pullConstW : List Write := constLeafW 10 ++ formW 0 32 10

/-- `col(pc, 0)`: its key's buffer (block 5) holding `pc`, its leaf (block 6), its `Form` at the frame's
offset 8. -/
def colPcW : List Write := ⟨11, 0, 8, .var 4⟩ :: colLeafW 12 11 ++ formW 0 8 12

/-- The registers until the push row is built: the `Flushes` (R14), `fp` (R15), `pc` (R12), `npc` (RBX),
`nfp` (R13). -/
def r1 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .var 3), (.r12, .var 4), (.rbx, .ptr 2 0), (.r13, .ptr 3 0)]

/-- The registers after it: the `Flushes`, `fp`, `pc`. -/
def r2 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .var 3), (.r12, .var 4)]

/-- And the pull row's buffer (RBX). -/
def r3 : List (Reg64 × Sym) := r2 ++ [(.rbx, .ptr 9 0)]

/-- After `pc`'s key: the `Flushes`, `fp`, the pull row's buffer. -/
def r4 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .var 3), (.rbx, .ptr 9 0)]

def post1 : Cut2 := mk 15 0 131 (r1 ++ [(.rbp, .var 7), (.rax, .var 21)]) []
def blk1 : Cut2 := mk 17 1 20 (r1 ++ [(.rbp, .var 7), (.rax, .ptr 7 0)]) []
def post2 : Cut2 := mk 20 1 136 (r1 ++ [(.rbp, .ptr 7 0), (.rax, .var 22)]) []
def blk2 : Cut2 := mk 22 2 45 (r1 ++ [(.rbp, .ptr 7 0), (.rax, .ptr 8 0)]) [] lcpiAligned
def post3 : Cut2 := mk 45 2 141 (r2 ++ [(.rax, .var 23)]) pushRowW
def blk3 : Cut2 := mk 47 3 50 (r2 ++ [(.rax, .ptr 9 0)]) pushRowW
def post4 : Cut2 := mk 50 3 146 (r3 ++ [(.rax, .var 24)]) pushRowW
def blk4 : Cut2 := mk 52 4 64 (r3 ++ [(.rax, .ptr 10 0)]) pushRowW lcpiAligned
def post5 : Cut2 := mk 64 4 151 (r3 ++ [(.rax, .var 25)]) (pushRowW ++ pullConstW)
def blk5 : Cut2 := mk 66 5 70 (r3 ++ [(.rax, .ptr 11 0)]) (pushRowW ++ pullConstW)
def post6 : Cut2 := mk 70 5 156 (r4 ++ [(.r13, .ptr 11 0), (.rax, .var 26)])
  (pushRowW ++ pullConstW ++ [⟨11, 0, 8, .var 4⟩])
def blk6 : Cut2 := mk 72 6 85 (r4 ++ [(.r13, .ptr 11 0), (.rax, .ptr 12 0)])
  (pushRowW ++ pullConstW ++ [⟨11, 0, 8, .var 4⟩])
def post7 : Cut2 := mk 85 6 161 (r4 ++ [(.rax, .var 27)]) (pushRowW ++ pullConstW ++ colPcW)
def blk7 : Cut2 := mk 87 7 91 (r4 ++ [(.rax, .ptr 13 0)]) (pushRowW ++ pullConstW ++ colPcW)
def post8 : Cut2 := mk 91 7 166 [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 9 0), (.r12, .ptr 13 0),
  (.rax, .var 28)] (pushRowW ++ pullConstW ++ colPcW ++ [⟨13, 0, 8, .var 3⟩])
def blk8 : Cut2 := mk 93 8 119 [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 9 0), (.r12, .ptr 13 0),
  (.rax, .ptr 14 0)] (pushRowW ++ pullConstW ++ colPcW ++ [⟨13, 0, 8, .var 3⟩])

/-- The pull row: its buffer (block 3) holds the constant's, `col(pc, 0)`'s and `col(fp, 0)`'s `Form`s; `fp`'s
key (block 7) and leaf (block 8); the row's `Vec` at the frame's offset 8. -/
def pullRowW : List Write :=
  formW 9 0 10 ++ formW 9 24 12 ++ formW 9 48 14 ++ [⟨13, 0, 8, .var 3⟩] ++ colLeafW 14 13 ++ vecW 0 8 9

/-- After `pair`: every block's words, the `Flushes` dirty. -/
def retp : Cut2 :=
  let c := mk 119 8 0 [(.rsp, .ptr 0 8)] (pushRowW ++ constLeafW 10 ++ ⟨11, 0, 8, .var 4⟩ :: colLeafW 12 11 ++
    pullRowW)
  { c with dirty := c.dirty ++ [(1, 0, 48)] }

end

end ProverAsm.Bus.X64.LayoutTables.SD
