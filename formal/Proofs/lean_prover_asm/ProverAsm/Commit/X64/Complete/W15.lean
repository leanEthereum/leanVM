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
# `MerkleBuilder::complete`: the counter's walk

The walk from `c15` (`w15`): the unit's index against the level's counters' count, its panic (`w15P`), or
the level's counters and `n >> h` (to `cX`); the edge's checks.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk w15 := run code (jumpTable code) cuts c15.i c15.S
sym_walk w15P := run code (jumpTable code) cuts 191 w15.S0

/-- The panic's state does not read the return address. -/
theorem w15_noRet : stFree none w15.S0 = true := by decide +kernel

/-- The ghosts at `cX`: the level's counters, `n >> h`, and the unit's counter. -/
def σ15 : List (Nat × Sym) :=
  [(37, .load 2 0 8), (38, .bin .shr .W64 (.var 20) (.var 23)),
    (39, .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.var 40) (.lit 8)))]

theorem e15_ok : edgeOkF 18 σ15 c15 cX 3 w15.S1 limF = true := by decide +kernel
theorem e15_cov : (c15.dirty ++ limF).all (covered σ15 [] c15 cX) = true := by decide +kernel
theorem e15_ww : writesWithin w15.S1 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
