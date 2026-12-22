module

public import ProverAsm.Commit.X64.Complete.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Complete.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete

/-!
# `MerkleBuilder::complete`: the arrival's walk

The walk from `cX` (`wX`): the `lock xadd` of `n >> h` into the unit's counter, then the return (not the
unit's last arrival), the unit's climb (`c8`) or the whole level's (`c2`); the edges' checks. The counter's
write (region 3) is the builder's, which no cut's dirty ranges cover: the leaves' writes are `limX`.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk wX := run code (jumpTable code) cuts cX.i cX.S

/-- The leaves' writes: the frame and the counter. -/
def limX : List (Nat × Nat × Nat) := limF ++ [(3, 0, 8)]

/-- The counter's new value. -/
def xaddV : Sym := .bin .add .W64 (.load 3 0 8) (.var 38)

/-- Each leaf writes the counter's new value, and only within `limX` (the climbs' leaves share `S1`). -/
theorem wX_mem : (∀ t < 8, findWrite 3 (0 + t) wX.S0.mem = some (xaddV, t)) ∧
    (∀ t < 8, findWrite 3 (0 + t) wX.S1.mem = some (xaddV, t)) := by decide +kernel

theorem wX_ww : writesWithin wX.S0 limX = true ∧ writesWithin wX.S1 limX = true := by decide +kernel

theorem eX_exit : exitOk fsz cX.toCut wX.S0 (.var 16) limX = true := by decide +kernel

/-- The ghosts at `c8`: the unit, `level + h`, the unit's first node. -/
def σX8 : List (Nat × Sym) := [(20, .var 31), (21, .var 24), (22, .bin .sub .W64 (.var 33) (.var 41)), (42, .load 1 256 8)]

/-- The ghosts at `c2`: the unit, `level + h`. -/
def σX2 : List (Nat × Sym) := [(20, .var 31), (21, .var 24), (42, .load 1 256 8)]

theorem eX8_ok : edgeOkF 18 σX8 cX c8 2 wX.S1 limX = true := by decide +kernel
theorem eX8_cov : (cX.dirty ++ limF).all (covered σX8 [] cX c8) = true := by decide +kernel
theorem eX2_ok : edgeOkF 18 σX2 cX c2 2 wX.S1 limX = true := by decide +kernel
theorem eX2_cov : (cX.dirty ++ limF).all (covered σX2 [] cX c2) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
