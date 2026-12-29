module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemory
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesMemory

/-!
# `Flushes::memory`'s cuts

`Flushes::memory(&mut self, address, count, values)` of the pinned assembly (`FlushesMemory.code`). The frame
(region 0) is the four pushes, 168 bytes of locals and the callees' return slot: 208 bytes below the return
address, RSP 8 into it, so the assembly's `o(%rsp)` is the frame's `o + 8`. Region 1 is the form `address` moved
in (RSI, 24 bytes, read-only); regions 2 to 5 are read-only label regions: `malloc`'s GOT slot, `.LCPI1187_0` (a
`constant` leaf's first 32 bytes, 32-byte aligned), `E::GEN` and `E::ONE`. The blocks the code fills are the
regions from 6 on, born.

The frame: the closure `side` (`prefix`'s address, `values`' address, `3`) at 8; `prefix = [constant(SEP_MEM),
address]` at 32 and 56 (the address's 24 bytes copied, the ghosts 22 to 24); `col(count, 0)` at 80; the push row's
`Vec<Form>` at 104; `col(count, 1)` at 128; the pull row's `Vec<Form>` at 152.

The cuts: after `malloc(544)` (`m1`) and its null test (`b1`); after the leaf that builds `constant(SEP_MEM)`
and copies the address (`x1`); after `col(count, 1)` (`c1`) and the first `counted` (`c2`); after `malloc(8)`
(`m2`, `b2`) and `malloc(544)` (`m3`, `b3`); after the leaf that builds `col(count, 0)` (`x3`); after the
second `counted` (`c3`), `pair` (`c4`) and `drop_glue::<[Form]>` (`c5`).

Ghosts: 2, 3, 4, 5 the entry's RCX (`values`), RDX (`count`), RSI (`address`), RDI (the `Flushes`); 18 to 21 the
label regions' addresses; 22 to 24 the address's words; 50 the constant's leaf, 51 and 52 `col(count, 0)`'s key's
buffer and leaf.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Arith (litsW)

set_option Elab.async false

@[expose] public section

/-- `Flushes::memory`'s constant. -/
abbrev lcpi : Label := ".LCPI1187_0"

/-- The label regions: `malloc`'s GOT slot, `.LCPI1187_0`, `E::GEN`, `E::ONE`. -/
def labs : List (Label × Nat) := gotLabs ["malloc"] ++ [(lcpi, 32), (genLabel, 24), (oneLabel, 24)]

/-- The label regions' words. -/
def labW : List Write := gotWords 1 ["malloc"] ++ litsW 3 [0, 0, 8, 0] ++ litsW 4 [2, 0, 0] ++ litsW 5 [1, 0, 0]

/-- `.LCPI1187_0` 32-byte aligned, which `vmovaps` reads. -/
def lcpiAligned : List (Sym × Nat) := [alignFactAt 3 0 32]

/-- The entry: the frame, the address, the label regions; `malloc` returns to 12. -/
def entry : Cut2 := Cut2.entry 208 [(4, 24)] labs labW 12 [1, 2, 3, 4, 5]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 208, 8, .var 16⟩, ⟨0, 200, 8, .var 15⟩, ⟨0, 192, 8, .var 14⟩, ⟨0, 184, 8, .var 12⟩, ⟨0, 176, 8, .var 1⟩]

/-- The callee-saved registers the code never writes: RBP and R13. -/
def keptR : List (Reg64 × Sym) := [(.rbp, .var 7), (.r13, .var 13)]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 2), (lcpi, 3), (genLabel, 4), (oneLabel, 5)]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 216), (4, 24), (18, 8), (19, 32), (20, 24), (21, 24)]

/-- A cut at `pc` with the registers `regs` besides RSP, the words `words` besides the pushes' and the label
regions', the blocks `bl` (base ghost, bytes; regions from 6 on, born); its walk's call returns to `ret`. -/
def mk (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (bl : List (Nat × Nat) := [])
    (bounds : List (Sym × Nat) := []) : Cut2 where
  i := pc
  ret := ret
  rs := rs0 ++ bl
  regs := (.rsp, .ptr 0 8) :: keptR ++ regs
  words := pushW ++ labW ++ words
  dirty := (0, 0, 208) :: bl.zipIdx.map fun (q, j) => (6 + j, 0, q.2)
  born := bl.zipIdx.map fun (_, j) => 6 + j
  labels := labsAt
  ro := [1, 2, 3, 4, 5]
  bounds := bounds

/-- The registers the code keeps: the `Flushes` (RBX), `count` (R14), the address (R12). -/
def kR : List (Reg64 × Sym) := [(.rbx, .var 5), (.r14, .var 3), (.r12, .ptr 1 0)]

/-- The address's words copied to the frame's 56 (the ghosts 22 to 24). -/
def addrW : List Write := [⟨0, 56, 8, .var 22⟩, ⟨0, 64, 8, .var 23⟩, ⟨0, 72, 8, .var 24⟩]

/-- The ghosts 22 to 24 the leaf from `b1` names: the address's words. -/
def addrLoads : List (Nat × Sym) := [(22, .load 1 0 8), (23, .load 1 8 8), (24, .load 1 16 8)]

/-- The closure `side` at the frame's 8: `prefix` (the frame's 32), `values` (ghost 2), `3`. -/
def envW : List Write := [⟨0, 8, 8, .ptr 0 32⟩, ⟨0, 16, 8, .var 2⟩, ⟨0, 24, 8, .lit 3⟩]

/-! ## `constant(SEP_MEM)`, `col(count, 1)` and the push row -/

/-- After `malloc(544)`, its result RAX (ghost 50); `handle_alloc_error` returns to 82. -/
def m1 : Cut2 := mk 12 82 (kR ++ [(.r15, .var 2), (.rax, .var 50)]) []

/-- The constant's leaf (region 6). -/
def b1 : Cut2 := mk 14 0 (kR ++ [(.r15, .var 2), (.rax, .ptr 6 0)]) [] [(50, 544)] lcpiAligned

/-- After the leaf: `constant(SEP_MEM)` at the frame's 32 (a record), the address copied; `col` returns to 32. -/
def x1 : Cut2 := mk 27 32 (kR ++ [(.r15, .var 2)]) addrW

/-- After `col(count, 1)` into the frame's 128; the first `counted` returns to 40. -/
def c1 : Cut2 := mk 32 40 (kR ++ [(.r15, .var 2)]) addrW

/-! ## `col(count, 0)` and the pull row -/

/-- After the first `counted` into the frame's 104; `malloc(8)` returns to 42. -/
def c2 : Cut2 := mk 40 42 (kR ++ [(.r15, .var 2)]) (addrW ++ envW)

/-- After `malloc(8)`, its result RAX (ghost 51); `handle_alloc_error` returns to 87. -/
def m2 : Cut2 := mk 42 87 (kR ++ [(.rax, .var 51)]) (addrW ++ envW)

/-- The key's buffer (region 6); `malloc(544)` returns to 48. -/
def b2 : Cut2 := mk 44 48 (kR ++ [(.rax, .ptr 6 0)]) (addrW ++ envW) [(51, 8)]

/-- After `malloc(544)`, its result RAX (ghost 52), the key `[count]` in region 6; `handle_alloc_error` returns
to 92. -/
def m3 : Cut2 := mk 48 92 (kR ++ [(.r15, .ptr 6 0), (.rax, .var 52)]) (addrW ++ envW ++ [⟨6, 0, 8, .var 3⟩])
  [(51, 8)]

/-- The leaf (region 7). -/
def b3 : Cut2 := mk 50 0 (kR ++ [(.r15, .ptr 6 0), (.rax, .ptr 7 0)]) (addrW ++ envW ++ [⟨6, 0, 8, .var 3⟩])
  [(51, 8), (52, 544)]

/-- After the leaf: `col(count, 0)` at the frame's 80 (a record); the second `counted` returns to 65. -/
def x3 : Cut2 := mk 61 65 kR (addrW ++ envW)

/-! ## `pair`, the drop and the return -/

/-- A cut of the tail at `pc`: the frame alone (the label regions are not apart from the entry's trees, which the
drop frees), the registers `regs` besides RSP, the words `words` besides the pushes'. -/
def mkT (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := pc
  ret := ret
  rs := [(17, 216)]
  regs := (.rsp, .ptr 0 8) :: keptR ++ regs
  words := pushW ++ words
  dirty := [(0, 0, 208)]

/-- After the second `counted` into the frame's 152; `pair` returns to 69. -/
def c3 : Cut2 := mkT 65 69 [(.rbx, .var 5)] addrW

/-- After `pair`; `drop_glue::<[Form]>` returns to 72. -/
def c4 : Cut2 := mkT 69 72 [] addrW

/-- After `drop_glue::<[Form]>`: the return. -/
def c5 : Cut2 := mkT 72 0 [] []

/-- The cuts' directives. -/
def cuts : List Nat := [12, 14, 27, 32, 40, 42, 44, 48, 50, 61, 65, 69, 72]

end

end ProverAsm.Bus.X64.LayoutTables.Memory
