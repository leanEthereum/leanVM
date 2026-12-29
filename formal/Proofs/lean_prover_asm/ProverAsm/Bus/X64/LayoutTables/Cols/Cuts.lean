module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2

/-!
# `cols`' cuts, shared by its four instances

`[&str; n]::try_map` with `cols`' closure (`n` = 3, 4, 5, 9) finds each name `j` among the columns in turn: an
outer loop on the column `i` reads the column's `&str` (16 bytes at `columns + 16 i`), an inner loop on the byte `k`
compares the column's bytes with the name's up to the shorter length, then the code tests that the bytes matched to
the end of both (`(r ^ len_c) | (r ^ len_n) = 0`, `r` the bytes matched). A match stores `i` and goes to the next
name (`i` back to `0`), a miss goes on to `i + 1`, and the last column missed panics (`panic_bounds_check`), which the
precondition (every name a column) excludes. After the last name the code stores the `n` indices at the result.

The instances differ only in registers and spills, so each copy `j` of the two loops has the same cuts up to them:

- `oCut` at the outer loop's head: the frame (region 0), the result (region 1, `8 n` bytes at RDI's ghost 5), the
  column's `&str` (region 2, 16 bytes, read-only, at `columns + 16 i`: an alias of the code's address, `hdrAt`);
- `iCut` at the inner loop's head: the frame, the result, and the two bytes the loop compares (regions 2 and 3, one
  byte each, read-only, at the column's and the name's pointer plus `k`: aliases `cAt`, `nAt`);
- `dCut` at the stores after the last name: the frame and the result.

Ghosts: 2, 3, 5 the entry's RCX (the columns' count), RDX (`columns`), RDI (the result); 20 the column `i`, 21 its
length, 22 its pointer, 23 the byte `k`, 24 the shorter length, 25 region 2's base at `oCut`, 26 and 27 regions 2's
and 3's at `iCut`, 28 and 29 the current name's pointer and length, `30 + j` name `j`'s index once found, `40 + 2 j`
and `41 + 2 j` name `j`'s pointer and length.

The edges' ghosts: `σE` from the entry to the first outer head (the names' words, read from the names' table, region
2 at the entry), `σOI` into the inner loop, `σII` round it, `σLoop` on to column `i + 1`, `σFound j` to the next name's
outer head, `σDone j` to the stores.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The pushed callee-saved registers and the return address, at the top of a frame of `fsz` bytes below the return
address. -/
def pushW (fsz : Nat) : List Write :=
  [⟨0, fsz, 8, .var 16⟩, ⟨0, fsz - 8, 8, .var 7⟩, ⟨0, fsz - 16, 8, .var 15⟩, ⟨0, fsz - 24, 8, .var 14⟩,
    ⟨0, fsz - 32, 8, .var 13⟩, ⟨0, fsz - 40, 8, .var 12⟩, ⟨0, fsz - 48, 8, .var 1⟩]

/-- The entry: the frame, the result (RDI, `8 n` bytes), the names' table (RSI, `16 n` bytes, read-only). -/
def entry (n fsz : Nat) : Cut2 := Cut2.entry fsz [(5, 8 * n), (4, 16 * n)] [] [] 0 [2]

/-- The column's `&str`, as the code computes its address: `columns + (i << 4)`. -/
def hdrAt : Sym := .bin .add .W64 (.var 3) (.bin .shl .W64 (.var 20) (.lit 4))

/-- The column's byte `k`, as the code computes its address. -/
def cAt : Sym := .bin .add .W64 (.var 22) (.var 23)

/-- The name's byte `k`, as the code computes its address. -/
def nAt : Sym := .bin .add .W64 (.var 28) (.var 23)

/-- The outer loop's head at directive `pc`: RSP the frame's base, the registers `regs`, the frame's words `w`
besides the pushes. -/
def oCut (n fsz pc : Nat) (regs : List (Reg64 × Sym)) (w : List Write) : Cut2 where
  i := pc
  rs := [(17, fsz + 8), (5, 8 * n), (25, 16)]
  regs := (.rsp, .ptr 0 0) :: regs
  words := pushW fsz ++ w
  dirty := [(0, 0, fsz)]
  ro := [2]
  aliases := [(hdrAt, 2, 0)]

/-- The inner loop's head at directive `pc`. -/
def iCut (n fsz pc : Nat) (regs : List (Reg64 × Sym)) (w : List Write) : Cut2 where
  i := pc
  rs := [(17, fsz + 8), (5, 8 * n), (26, 1), (27, 1)]
  regs := (.rsp, .ptr 0 0) :: regs
  words := pushW fsz ++ w
  dirty := [(0, 0, fsz)]
  ro := [2, 3]
  aliases := [(cAt, 2, 0), (nAt, 3, 0)]

/-- The stores after the last name, at directive `pc`. -/
def dCut (n fsz pc : Nat) (regs : List (Reg64 × Sym)) (w : List Write) : Cut2 where
  i := pc
  rs := [(17, fsz + 8), (5, 8 * n)]
  regs := (.rsp, .ptr 0 0) :: regs
  words := pushW fsz ++ w
  dirty := [(0, 0, fsz)]

/-! ## The edges' ghosts -/

/-- Into the first outer head: column `0`, the first name current, each name's words from the names' table. -/
def σE (n : Nat) : List (Nat × Sym) :=
  [(20, .lit 0), (25, .var 3), (28, .load 2 0 8), (29, .load 2 8 8)] ++
    (List.range n).flatMap fun j => [(40 + 2 * j, .load 2 (16 * j) 8), (41 + 2 * j, .load 2 (16 * j + 8) 8)]

/-- The shorter of the column's length (the `&str`'s word 8) and the name's, at the outer head. -/
def minO : Sym := .ite (.cmp .ult .W64 (.load 2 8 8) (.var 29)) (.load 2 8 8) (.var 29)

/-- Into the inner loop, at byte `0`: the column's length and pointer, the shorter length. -/
def σOI : List (Nat × Sym) :=
  [(21, .load 2 8 8), (22, .load 2 0 8), (23, .lit 0), (24, minO), (26, .load 2 0 8), (27, .var 28)]

/-- `k + 1`. -/
def kNext : Sym := .bin .add .W64 (.var 23) (.lit 1)

/-- Round the inner loop: byte `k + 1`. -/
def σII : List (Nat × Sym) :=
  [(23, kNext), (26, .bin .add .W64 (.var 22) kNext), (27, .bin .add .W64 (.var 28) kNext)]

/-- `i + 1`. -/
def iNext : Sym := .bin .add .W64 (.var 20) (.lit 1)

/-- On to column `i + 1`. -/
def σLoop : List (Nat × Sym) := [(20, iNext), (25, .bin .add .W64 (.var 3) (.bin .shl .W64 iNext (.lit 4)))]

/-- Name `j` found at column `i`: its index stored, name `j + 1` current, column `0`. -/
def σFound (j : Nat) : List (Nat × Sym) :=
  [(20, .lit 0), (25, .var 3), (30 + j, .var 20), (28, .var (42 + 2 * j)), (29, .var (43 + 2 * j))]

/-- The last name, `j`, found at column `i`: its index stored. -/
def σDone (j : Nat) : List (Nat × Sym) := [(30 + j, .var 20)]

end

end ProverAsm.Bus.X64.LayoutTables.Cols
