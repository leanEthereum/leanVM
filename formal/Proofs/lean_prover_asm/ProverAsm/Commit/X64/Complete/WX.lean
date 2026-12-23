module

public import ProverAsm.Commit.X64.Complete.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Cfg.Step1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Complete.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete

/-!
# `MerkleBuilder::complete`: the arrival's walk

The `lock xadd` (`cX`) is one instruction, one machine step (`At2.step1_at`) to `cXa`, its symbolic state
`sXa`: it adds `n >> h` to the unit's counter (region 3), R9 the counter's old value (ghost 44, `σXa`). The
counter's write (region 3) is the builder's, which no cut's dirty ranges cover: the step's writes are `limX`.
`cXa` drops the counters' outer box and the counter: the walk from it accesses neither.
From `cXa` the walk (`wXa`) goes to the return (not the unit's last arrival), the unit's climb (`c8`) or the
whole level's (`c2`), writing only the frame.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

/-- The `lock xadd`'s writes: the frame and the counter. -/
def limX : List (Nat × Nat × Nat) := limF ++ [(3, 0, 8)]

/-- The counter's new value. -/
def xaddV : Sym := .bin .add .W64 (.load 3 0 8) (.var 38)

/-- The ghost at `cXa`: the counter's old value. -/
def σXa : List (Nat × Sym) := [(44, .load 3 0 8)]

/-- **The `lock xadd`**: one instruction the symbolic executor steps, falling through to `cXa`, writing the
counter's new value and only within `limX`. -/
theorem sXa_ok : ((stepAt code cX.i cX.S).all fun S => edgeOkF 18 σXa cX cXa 2 S limX &&
    writesWithin S limX && (List.range 8).all fun t => decide (findWrite 3 (0 + t) S.mem = some (xaddV, t))) =
    true := by decide +kernel

theorem eXa_cov : (cX.dirty ++ limF).all (covered σXa [] cX cXa) = true := by decide +kernel

theorem sXa_some : (stepAt code cX.i cX.S).isSome = true := by decide +kernel

sym_walk wXa := run code (jumpTable code) cuts cXa.i cXa.S

theorem wXa_ww : writesWithin wXa.S0 limF = true ∧ writesWithin wXa.S1 limF = true := by decide +kernel

theorem eXa_exit : exitOk fsz cXa.toCut wXa.S0 (.var 16) limF = true := by decide +kernel

/-- The ghosts at `c8`: the unit, `level + h`, the unit's first node. -/
def σX8 : List (Nat × Sym) := [(20, .var 31), (21, .var 24), (22, .bin .sub .W64 (.var 33) (.var 41)), (42, .load 1 256 8)]

/-- The ghosts at `c2`: the unit, `level + h`. -/
def σX2 : List (Nat × Sym) := [(20, .var 31), (21, .var 24), (42, .load 1 256 8)]

theorem eX8_ok : edgeOkF 18 σX8 cXa c8 2 wXa.S1 limF = true := by decide +kernel
theorem eX8_cov : (cXa.dirty ++ limF).all (covered σX8 [] cXa c8) = true := by decide +kernel
theorem eX2_ok : edgeOkF 18 σX2 cXa c2 2 wXa.S1 limF = true := by decide +kernel
theorem eX2_cov : (cXa.dirty ++ limF).all (covered σX2 [] cXa c2) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
