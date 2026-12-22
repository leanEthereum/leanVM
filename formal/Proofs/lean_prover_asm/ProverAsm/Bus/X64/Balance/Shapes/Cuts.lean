module

public import ProverAsm.Bus.X64.Balance.Kit

/-!
# `prove_balance`'s shapes: the cuts

`build_leaves`' shapes (directives 1584 to 1797): the `(rows, width)` pair of each `LeafBlock` (88 bytes, `rows`
at `40`, the width at `48`) with at least four rows, collected into a `Vec<(usize, usize)>` at `272(%rsp)` (frame
offset `280`: capacity, buffer, length). A first loop (`.LBB332_185`, 1584) skips the blocks with fewer rows; at
the first other, `malloc(64)` and the pair stored; a second loop (`.LBB332_189`, 1605) pushes the others, growing
the `Vec` through `do_reserve_and_handle` when it is full.

The cuts, past `Balance.cuts`' (`extra`): the loops' bodies, where the block read is a region (`c1587`, `c1608`),
the block `malloc` handed out (`c1598`) and the slot a pair is stored in (`c1625`).

Ghosts from 31: the blocks' bytes left (31), the next block (32), the blocks' end (33); the `LeafBlock`s' `Vec`
(`648(%rsp)`: capacity 34, buffer 35, length 36); `malloc`'s block (37); the shapes' `Vec`'s length (38), the pushed
pairs less one (39), its buffer (40) and capacity (41); RBP and R15 the pair being pushed (42, 43); the slot's address
(44).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The cuts this part adds to `Balance.cuts`: the loops' bodies, `malloc`'s block, the stored pair's slot. -/
def extraShapes : List Nat := [1587, 1598, 1608, 1625, 1644, 1702, 1773]

/-- The cuts the shapes' walks stop at. -/
def cutsS : List Nat := cuts ++ extraShapes

/-- The `LeafBlock`s' `Vec` at `648(%rsp)`: capacity (34), buffer (35), length (36). -/
def blocksW : List Write := [⟨0, 656, 8, .var 34⟩, ⟨0, 664, 8, .var 35⟩, ⟨0, 672, 8, .var 36⟩]

/-- **The shapes' first loop's head** (`.LBB332_185`, 1584), the boundary with the levels: RAX the blocks' bytes
left (`88` each, ghost 31), R12 the next block (32), R13 the blocks' end (33). -/
def c1584 : Cut2 where
  i := 1584
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r12, .var 32), (.r13, .var 33)]
  words := baseW ++ blocksW
  dirty := dirtyF
  labels := labsF
  ro := roF

/-- The block a loop reads, 88 bytes at ghost 32 (region 7, born, read-only). -/
def blockR : List (Nat × Nat) := rsF ++ [(32, 88)]

/-- **The first loop's body** (1587): the block at R12 (region 7); `malloc` returns to 1596. -/
def c1587 : Cut2 where
  i := 1587
  rs := blockR
  regs := [(.rsp, .ptr 0 8), (.rax, .var 31), (.r12, .ptr 7 0), (.r13, .var 33)]
  words := baseW ++ blocksW
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  ret := 1596

/-- **After `malloc(64)`** (1596): RAX its block (37), RBX and R14 the first pair (38, 39). -/
def c1596 : Cut2 where
  i := 1596
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rax, .var 37), (.rbx, .var 38), (.r14, .var 39), (.r12, .var 32),
    (.r13, .var 33)]
  words := baseW ++ blocksW
  dirty := dirtyF
  labels := labsF
  ro := roF

/-- **`malloc`'s block** (1598), 64 bytes at ghost 37 (region 7, born). -/
def c1598 : Cut2 where
  i := 1598
  rs := rsF ++ [(37, 64)]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 7 0), (.rbx, .var 38), (.r14, .var 39), (.r12, .var 32),
    (.r13, .var 33)]
  words := baseW ++ blocksW
  dirty := dirtyF ++ [(7, 0, 64)]
  labels := labsF
  ro := roF
  born := [7]

/-- The shapes' `Vec` at `272(%rsp)`: capacity (41), buffer (40), length (38). -/
def vecW : List Write := [⟨0, 280, 8, .var 41⟩, ⟨0, 288, 8, .var 40⟩, ⟨0, 296, 8, .var 38⟩]

/-- The second loop's registers: R12 the next block, R13 the end, RBX the length, R14 the pushed pairs less one,
RAX the buffer. -/
def loop2R : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .var 38), (.r14, .var 39), (.r13, .var 33)]

/-- **The second loop's head** (`.LBB332_189`, 1605). -/
def c1605 : Cut2 where
  i := 1605
  rs := rsF
  regs := loop2R ++ [(.r12, .var 32)]
  words := baseW ++ blocksW ++ vecW
  dirty := dirtyF
  labels := labsF
  ro := roF

/-- **The second loop's body** (1608): the block at R12 (region 7); `do_reserve_and_handle` returns to 1621. -/
def c1608 : Cut2 where
  i := 1608
  rs := blockR
  regs := loop2R ++ [(.r12, .ptr 7 0)]
  words := baseW ++ blocksW ++ vecW
  dirty := dirtyF
  labels := labsF
  ro := roF ++ [7]
  born := [7]
  ret := 1621

/-- **After `do_reserve_and_handle`** (1621): the `Vec`'s capacity and buffer (41, 40), RBP and R15 the pair
(42, 43). -/
def c1621 : Cut2 where
  i := 1621
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 38), (.r14, .var 39), (.r13, .var 33), (.r12, .var 32),
    (.rbp, .var 42), (.r15, .var 43)]
  words := baseW ++ blocksW ++ vecW
  dirty := dirtyF
  labels := labsF
  ro := roF

/-- **The pair's slot** (1625), 16 bytes at ghost 44 (region 7, born), the buffer plus `16 ·` the length. -/
def c1625 : Cut2 where
  i := 1625
  rs := rsF ++ [(44, 16)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 40), (.rcx, .bin .shl .W64 (.var 38) (.lit 4)), (.rbx, .var 38),
    (.r14, .var 39), (.r13, .var 33), (.r12, .var 32), (.rbp, .var 42), (.r15, .var 43)]
  words := baseW ++ blocksW ++ vecW
  dirty := dirtyF ++ [(7, 0, 16)]
  labels := labsF
  ro := roF
  born := [7]
  aliases := [(.bin .add .W64 (.var 40) (.bin .shl .W64 (.var 38) (.lit 4)), 7, 0)]

/-- **The shapes collected** (`.LBB332_197`, 1644), RBX their count (38); with none, the tasks' first `next`
returns to 2281. -/
def c1644 : Cut2 where
  i := 1644
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 38)]
  words := baseW ++ blocksW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 2281

/-- **The shapes' sort** (`.LBB332_207`, 1702), at least two: RBX their count (38), R14 it less one (39);
`insertion_sort_shift_left` returns to 1708. -/
def c1702 : Cut2 where
  i := 1702
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 38), (.r14, .var 39)]
  words := baseW ++ blocksW
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 1708

/-- **`ipnsort`'s call** (`.LBB332_225`, 1773), at least 21 shapes; it returns to 1777. -/
def c1773 : Cut2 := { c1702 with i := 1773, ret := 1777 }

end

end ProverAsm.Bus.X64.Balance
