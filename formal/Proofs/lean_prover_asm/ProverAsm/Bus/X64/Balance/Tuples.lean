module

public import ProverAsm.Bus.X64.Balance.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Entry
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- The tuples' block's address at `600(%rsp)` (ghost 33). -/
def blkW : Write := slotW 600 (.var 33)

/-- **The tuples' loop's head** (61) at tuple `k` (ghost 37): region 7 the tuple's 16 bytes (base ghost 34, the
block's `16 k`), RCX `8` into it; R14 what is left of the bytecode's length (38), RSI the tuple's column (39), RDX
the column's bytes (41). `layout` (75) returns to 76. -/
def c61 : Cut2 where
  i := 61
  rs := rsF ++ [(34, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .bin .shr .W64 (.var 27) (.lit 4)), (.r12, .var 4), (.r13, .var 37),
    (.r14, .var 38), (.rcx, .ptr 7 8), (.rsi, .var 39), (.rdx, .var 41), (.r15, .var 2), (.rbp, .var 8)]
  words := baseW ++ entryW ++ [blkW]
  dirty := dirtyF ++ [(7, 0, 16)]
  born := [7]
  labels := labsF
  ro := roF
  ret := 76

/-- **Before `layout` of the push side** (75): RDI the layout's place in the frame (`1296(%rsp)`), RSI and RDX the push
blocks (ghost 4) and their count (3), RBX the count and R12 the blocks too. -/
def c75 : Cut2 where
  i := 75
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 0 1304), (.rsi, .var 4), (.rdx, .var 3), (.rbx, .var 3), (.r12, .var 4),
    (.r15, .var 2), (.rbp, .var 8)]
  words := baseW ++ entryW ++ [blkW]
  dirty := dirtyF
  labels := labsF
  ro := roF
  ret := 76

/-- The cuts of part A's walks: `cuts` and the calls of `layout`. -/
def cutsA : List Nat := cuts ++ [75]

sym_walk w46 := run code jumpTargets cutsA c46.i c46.S
sym_walk w61 := run code jumpTargets cutsA c61.i c61.S

/-- The ghosts at the loop's entry: the first tuple (`k = 0`), all the length left (the remainder is zero), the
bytecode's first column, `8` bytes a row. -/
def σ46 : List (Nat × Sym) :=
  [(34, .bin .sub .W64 (.bin .add .W64 (.var 33) (.lit 8)) (.lit 8)), (37, .lit 0), (38, .bin .sub .W64 (.var 27) (.var 35)), (39, .var 26),
    (41, .bin .mul .W64 (.bin .shr .W64 (.var 27) (.lit 4)) (.lit 8))]

/-- The ghosts round the loop: the next tuple, 16 bytes on. -/
def σ61 : List (Nat × Sym) :=
  [(34, .bin .sub .W64 (.ptr 7 24) (.lit 8)), (37, .bin .add .W64 (.var 37) (.lit 1)),
    (38, .bin .sub .W64 (.var 38) (.bin .shr .W64 (.var 27) (.lit 4))), (39, .bin .add .W64 (.var 41) (.var 39))]

/-- The writes: the frame below the return address, the tuple. -/
def limT : List (Nat × Nat × Nat) := [(0, 0, fsz), (7, 0, 16)]

/-- The edges' checks. -/
theorem e46_61 : edgeOk2 σ46 c46 c61 7 w46.S1 limE = true := by decide +kernel
theorem e61_61 : edgeOk2 σ61 c61 c61 7 w61.S0 limT = true := by decide +kernel
theorem e61_75 : edgeOk2 [] c61 c75 7 w61.S1 limT = true := by decide +kernel
theorem e46_75 : edgeOk2 [] c46 c75 7 w46.S2 limE = true := by decide +kernel

/-- The walks' panic leaf (`malloc`'s null): RSP 8 into the frame. -/
theorem w46_rsp : w46.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The fill's writes, in both leaves of `w61`: the tuple's address (ghost 39) at 0, its length at 8. -/
theorem w61_writes : (∀ t < 8, findWrite 7 t w61.S0.mem = some (.var 39, t) ∧
      findWrite 7 (8 + t) w61.S0.mem = some (.bin .shr .W64 (.var 27) (.lit 4), t)) ∧
    ∀ t < 8, findWrite 7 t w61.S1.mem = some (.var 39, t) ∧
      findWrite 7 (8 + t) w61.S1.mem = some (.bin .shr .W64 (.var 27) (.lit 4), t) := by decide +kernel

/-- The edges' dirty ranges: the frame's and the result's carried; a tuple's region left behind (the block). -/
theorem cov46 : (c46.dirty ++ limE).all (covered σ46 [] c46 c61) = true := by decide +kernel
theorem cov61 : ((c61.dirty ++ limT).filter (·.1 != 7)).all (covered σ61 [] c61 c61) = true := by decide +kernel
theorem cov75 : ((c61.dirty ++ limT).filter (·.1 != 7)).all (covered [] [] c61 c75) = true := by decide +kernel
theorem lim7 : ∀ q ∈ c61.dirty ++ limT, q.1 = 7 → q.2.1 = 0 ∧ q.2.2 = 16 := by decide +kernel

theorem w_within : writesWithin w46.S1 limE = true ∧ writesWithin w61.S0 limT = true ∧
    writesWithin w61.S1 limT = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance
