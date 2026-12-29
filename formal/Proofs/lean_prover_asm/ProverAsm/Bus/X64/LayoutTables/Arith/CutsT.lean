module

public import ProverAsm.Bus.X64.LayoutTables.Arith.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W1

/-!
# `flushes_arith`'s cuts: the tail

From `t0`, which both branches reach with `memory`'s `values` at the frame's 40, 64 and 88: the address
`prod(fp, o_c, 0)` inline as for the two `memory_cols` (a key's buffer from `malloc(16)`, region 9, the key
`[min(o_c, fp), max(o_c, fp)]` the ghosts 55 and 56, a leaf from `malloc(544)`, region 10), a record at the frame's 216
(`d17`); `memory(address, cnt_c, values)` (`m17`, back at `c9`); the `Flushes` copied to the result,
`drop_glue::<[Form]>` of the values (back at `c10`); the return.

The result (RDI, 48 bytes, the ghost 5) is a region of the cuts from `m17` on, region 1, which only `c10`'s walk
writes. These cuts have no label region: the precondition does not place the result apart from `TOWER_LANES`, and
no walk from `m17` on reads one. At `m17` and `c9` the frame's 472 holds the result's address; at `c9` and `c10` the
frame's 424 to 472, the `Flushes` after `memory`, are the ghosts 70 to 75, the words `memory` wrote (`resM6`), and at
`c10` the result's six words are those ghosts too.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (keyW)

set_option Elab.async false

@[expose] public section

/-- A cut from `m17` on, at `pc`: the frame and the result, the registers `regs` besides RSP, the words `words`
besides the pushes', the ranges `dirtyR` besides the frame; its walk's call returns to `ret`. -/
def mkR (pc ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (dirtyR : List (Nat × Nat × Nat) := []) :
    Cut2 where
  i := pc
  ret := ret
  rs := [(17, 696), (5, 48)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ words
  dirty := (0, 0, 688) :: dirtyR

/-- The tail's cut directives. -/
def cutsT : List Nat := cutsA ++ [795, 797, 807, 809, 820, 824, 825, 834]

/-- After `malloc(16)` (ghost 50), `fp` in RBX; `handle_alloc_error` back at 929. -/
def p16 : Cut2 := mk 795 929 [(.rbx, .var 32), (.rax, .var 50)] tailW

/-- The key's buffer (region 9); `malloc(544)` returns to 807. -/
def n16 : Cut2 := mk 797 807 [(.rbx, .var 32), (.rax, .ptr 9 0)] tailW [(50, 16)]

/-- After `malloc(544)` (ghost 51), the key `[min, max]` (ghosts 55, 56); `handle_alloc_error` back at 934. -/
def p17 : Cut2 := mk 807 934 [(.r14, .ptr 9 0), (.rax, .var 51)] (tailW ++ keyW 9 [.var 55, .var 56]) [(50, 16)]

/-- The leaf (region 10); the walk ends at `d17`. -/
def n17 : Cut2 :=
  mk 809 0 [(.r14, .ptr 9 0), (.rax, .ptr 10 0)] (tailW ++ keyW 9 [.var 55, .var 56]) [(50, 16), (51, 544)]

/-- The address a record at the frame's 216, its height word `0`. -/
def d17 : Cut2 := mk 820 0 [] (tailW ++ htA)

/-- The frame's word at 472: the result's address. -/
def tailR : List Write := [⟨0, 472, 8, .ptr 1 0⟩]

/-- The frame's 424 to 472, the `Flushes` after `memory`: the ghosts 70 to 75. -/
def flW : List Write := (List.range 6).map fun i => ⟨0, 424 + 8 * i, 8, .var (70 + i)⟩

/-- Those words `memory` writes, ghosts at `c9`. -/
def resM6 : List (Nat × Nat × Nat) := (List.range 6).map fun i => (0, 424 + 8 * i, 70 + i)

/-- The result's six words: the ghosts 70 to 75. -/
def resW : List Write := (List.range 6).map fun i => ⟨1, 8 * i, 8, .var (70 + i)⟩

/-- `memory`'s arguments: RDI the `Flushes` (the frame's 424), RSI the address (216), RCX the values (40), RDX
`cnt_c`; `memory` returns to 825. -/
def m17 : Cut2 :=
  mkR 824 825 [(.rdi, .ptr 0 424), (.rsi, .ptr 0 216), (.rcx, .ptr 0 40), (.rdx, .var 38)] (tailR ++ htA)

/-- After `memory`; `drop_glue::<[Form]>` returns to 834. -/
def c9 : Cut2 := mkR 825 834 [] (tailR ++ flW)

/-- After `drop_glue::<[Form]>`: the result written. -/
def c10 : Cut2 := mkR 834 0 [] (flW ++ resW) [(1, 0, 48)]

end

end ProverAsm.Bus.X64.LayoutTables.Arith
