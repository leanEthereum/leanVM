module

public import ProverAsm.Commit.X64.Complete.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import ProverAsm.Commit.X64.Complete.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete

/-!
# `MerkleBuilder::complete`: the unit's walks

The walk from `c12` (`w12`): the width at `level + h`, its zero's panic (`w12P`), the unit `min(width, 1024)`,
and the division of `first >> h` by it, 64-bit (`wD64`) or, below `2^32`, 32-bit (`wD32`), each continued from
the state `step_div` leaves to `c15` or the bounds check's panic (`wD64P`, `wD32P`); the edges' checks.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk w12 := run code (jumpTable code) cuts c12.i c12.S
sym_walk wD32 := run code (jumpTable code) cuts 108 (afterDiv 40 41 w12.S1)
sym_walk wD64 := run code (jumpTable code) cuts 99 (afterDiv 40 41 w12.S2)
sym_walk w12P := run code (jumpTable code) cuts 188 w12.S0
sym_walk wD32P := run code (jumpTable code) cuts 184 wD32.S0
sym_walk wD64P := run code (jumpTable code) cuts 184 wD64.S1

/-- The panics' states do not read the return address. -/
theorem w12_noRet : stFree none w12.S0 = true ∧
    stFree none wD32.S0 = true ∧
    stFree none wD64.S1 = true := by
  decide +kernel

/-- The divisions. -/
theorem code98 : code[98]? = some (divDir .W64 .rsi) := by decide +kernel
theorem code107 : code[107]? = some (divDir .W32 .rsi) := by decide +kernel

/-- `c12` mentions neither the quotient's ghost nor the remainder's. -/
theorem c12_free40 : stFree (some 40) c12.S = true := by decide +kernel
theorem c12_free41 : stFree (some 41) c12.S = true := by decide +kernel

/-- The divisions' operands: `first >> h` (its low half for `divl`) by the unit, RDX zero. -/
theorem w12_regs32 : w12.S1.reg .rax = some (.un .trunc .W32 (.bin .shr .W64 (.var 22) (.var 23))) ∧
    w12.S1.reg .rdx = some (.lit 0) ∧ w12.S1.reg .rsi = some unitSym := by decide +kernel
theorem w12_regs64 : w12.S2.reg .rax = some (.bin .shr .W64 (.var 22) (.var 23)) ∧
    w12.S2.reg .rdx = some (.lit 0) ∧ w12.S2.reg .rsi = some unitSym := by decide +kernel

/-- The ghosts at `c15`: the unit, the low six bits of `level + h`, `first >> h`, the counters' outer box and
`16 (level + h)`, and their sum, the level's entry. -/
def σ12 : List (Nat × Sym) :=
  [(31, unitSym), (32, r10Sym), (33, .bin .shr .W64 (.var 22) (.var 23)), (34, .load 1 272 8),
    (35, .bin .shl .W64 (.var 24) (.lit 4)),
    (36, .bin .add .W64 (.load 1 272 8) (.bin .shl .W64 (.var 24) (.lit 4)))]

theorem eD32_ok : edgeOkF 18 σ12 c12 c15 2 wD32.S1 limF = true := by decide +kernel
theorem eD32_cov : (c12.dirty ++ limF).all (covered σ12 [] c12 c15) = true := by decide +kernel
theorem eD32_ww : writesWithin wD32.S1 limF = true := by decide +kernel
theorem eD64_ok : edgeOkF 18 σ12 c12 c15 2 wD64.S0 limF = true := by decide +kernel
theorem eD64_ww : writesWithin wD64.S0 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
