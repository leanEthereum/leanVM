module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public meta import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemoryCols
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemoryCols

/-!
# `Flushes::memory_cols`' cuts

The frame (region 0) is the six pushes, 168 bytes of locals and the callees' return slot: 224 bytes below the return
address, RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`. Region 1 is `columns[0]` (RCX, 8 bytes),
regions 2 to 5 the label regions: the GOT slots of `malloc` and `free`, `.LCPI1194_0`, `E::ONE`. Regions 6 and 7 are
`columns[1]` and `columns[2]`, or `columns[0]` again when the slice is shorter; all of these are read-only. The blocks
that the code fills are the regions from 8 on.

Limb `i` (`0` to `2`): `constant(0)`'s leaf (`p`, `z`); with no column it is the limb's value. With a column `c`
(`a`, which reads it), `col(c, 0)`: the key (`i`, `j`), the leaf (`k`, `l`), the free of the zero leaf (`e`), the form
(`d`). The first two values are at the frame's 104 and 128 (`u`), the three at 24 at `v`, where `memory` is called;
then the drop of the values (`w`) and the return (`x`).

Ghosts: 2 to 5 and 8 the entry's RCX (the slice), RDX (`count`), RSI (the address), RDI (the `Flushes`), R8 (the
slice's length); 18 to 21 the label regions; 22 and 23 the second and third column's addresses, 24 the slice's; 40 the
column read; 41 and 42 the zero leaf and the new one; 50 to 52 the blocks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryCols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Arith (litsW)

set_option Elab.async false

@[expose] public section

/-- `Flushes::memory_cols`' constant: the first 32 bytes of a `constant` leaf. -/
abbrev lcpi : Label := ".LCPI1194_0"

/-- The label regions: the GOT slots, the constants. -/
def labs : List (Label × Nat) := gotLabs ["malloc", "free"] ++ [(lcpi, 32), (oneLabel, 24)]

/-- The label regions' words. -/
def labW : List Write := gotWords 1 ["malloc", "free"] ++ litsW 4 [0, 0, 8, 0] ++ litsW 5 [1, 0, 0]

/-- The label regions of every cut. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 2), (gotLabel "free", 3), (lcpi, 4), (oneLabel, 5)]

/-- The entry: the frame, the first column, the label regions. -/
def entry : Cut2 := Cut2.entry 224 [(2, 8)] labs labW 0 [1, 2, 3, 4, 5]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 224, 8, .var 16⟩, ⟨0, 216, 8, .var 7⟩, ⟨0, 208, 8, .var 15⟩, ⟨0, 200, 8, .var 14⟩, ⟨0, 192, 8, .var 13⟩,
    ⟨0, 184, 8, .var 12⟩, ⟨0, 176, 8, .var 1⟩]

/-- `count` and the address, saved in the frame. -/
def argW : List Write := [⟨0, 96, 8, .var 3⟩, ⟨0, 16, 8, .var 4⟩]

/-- The regions of every cut before `v` that are not its blocks. -/
def rs0 : List (Nat × Nat) := [(17, 232), (2, 8), (18, 8), (19, 8), (20, 32), (21, 24), (22, 8), (23, 8)]

/-- A cut at `pc`: the registers `regs` besides the slice, its length and the `Flushes`, the blocks `bl`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: (.r15, .var 5) :: (.r12, .var 24) :: (.r13, .var 8) :: regs
  words := pushW ++ labW ++ argW ++ words
  dirty := (0, 0, 224) :: bl.zipIdx.map fun (q, j) => (8 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 8 + j
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6, 7]
  bounds := bounds

/-- Before the first `malloc`, which returns to 15. -/
def s0 : Cut2 := mk 13 15 [] []

/-! ## A limb -/

/-- After `malloc(544)` for limb `i`'s zero leaf, its result RAX (ghost 50); `handle_alloc_error` returns to 190. -/
def p (i : Nat) : Cut2 := mk ([15, 55, 100].getD i 0) 190 [(.rax, .var 50)] []

/-- The zero leaf (region 8), `.LCPI1194_0` 32-byte aligned. -/
def z (i : Nat) : Cut2 := mk ([17, 57, 102].getD i 0) 0 [(.rax, .ptr 8 0)] [] [(50, 544)] [alignFactAt 4 0 32]

/-- With a column for limb `i`; `malloc(8)` returns to the next cut. -/
def aN (i : Nat) : Cut2 :=
  mk ([27, 69, 114].getD i 0) ([31, 73, 118].getD i 0) [(.rbp, .ptr 8 0)] [] [(50, 544)]

/-- Column `i`'s region. -/
def colR (i : Nat) : Nat := [1, 6, 7].getD i 0

/-- `aN` with the slice's address (ghost 24) `8 i` bytes before column `i`. -/
def a (i : Nat) : Cut2 := { aN i with aliases := [(.var 24, colR i, -(8 * i : Int))] }

/-- After `malloc(8)`, its result RAX (ghost 51), the column the ghost 40. -/
def i1 (i : Nat) : Cut2 :=
  mk ([31, 73, 118].getD i 0) ([175, 196, 207].getD i 0) [(.rbp, .ptr 8 0), (.r14, .var 40), (.rax, .var 51)] []
    [(50, 544)]

/-- The key's buffer (region 9); `malloc(544)` returns to the next cut. -/
def j1 (i : Nat) : Cut2 :=
  mk ([33, 75, 120].getD i 0) ([37, 79, 124].getD i 0) [(.rbp, .ptr 8 0), (.r14, .var 40), (.rax, .ptr 9 0)] []
    [(50, 544), (51, 8)]

/-- After `malloc(544)`, its result RAX (ghost 52), the key `[c]` in region 9. -/
def k1 (i : Nat) : Cut2 :=
  mk ([37, 79, 124].getD i 0) ([180, 201, 212].getD i 0) [(.rbp, .ptr 8 0), (.rbx, .ptr 9 0), (.rax, .var 52)]
    [⟨9, 0, 8, .var 40⟩] [(50, 544), (51, 8)]

/-- The leaf (region 10). -/
def l1 (i : Nat) : Cut2 :=
  mk ([39, 81, 126].getD i 0) 0 [(.rbp, .ptr 8 0), (.rbx, .ptr 9 0), (.rax, .ptr 10 0)] [⟨9, 0, 8, .var 40⟩]
    [(50, 544), (51, 8), (52, 544)]

/-- The leaf written, the zero leaf (ghost 41) to free; `free` returns to the next cut. -/
def e1 (i : Nat) : Cut2 :=
  mk ([48, 90, 135].getD i 0) ([50, 92, 137].getD i 0) [(.rbp, .var 41), (.r14, .var 42)] []

/-- The zero leaf freed, the new leaf the ghost 42. -/
def d1 (i : Nat) : Cut2 := mk ([50, 92, 137].getD i 0) 0 [(.r14, .var 42)] []

/-- Limb `i`'s value (`i` is `0` or `1`) at the frame's `104 + 24 i`; `malloc(544)` returns to the next cut. -/
def u (i : Nat) : Cut2 := mk ([53, 97].getD i 0) ([55, 100].getD i 0) [] []

/-! ## `memory`, the drop and the return -/

/-- A cut of the tail at `pc`: the frame alone. -/
def mkT (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := pc
  ret := ret
  rs := [(17, 232)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ words
  dirty := [(0, 0, 224)]

/-- The three values at the frame's 24; `memory` returns to 156. -/
def v : Cut2 := mkT 150 156 [(.r15, .var 5)] argW

/-- After `memory`; the drop of the values returns to 159. -/
def w : Cut2 := mkT 156 159 [] []

/-- The return. -/
def x : Cut2 := mkT 159 0 [] []

/-- The cuts' directives. -/
def cuts : List Nat :=
  [13, 15, 17, 27, 31, 33, 37, 39, 48, 50, 53, 55, 57, 69, 73, 75, 79, 81, 90, 92, 97, 100, 102, 114, 118, 120, 124,
    126, 135, 137, 150, 156, 159]

end

end ProverAsm.Bus.X64.LayoutTables.MemoryCols
