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
# `MerkleBuilder::complete`: the entry's walk

The walk from the entry (`wEntry`): `n` the whole level's width (to `c2`) or not (to `c8`); the edges' checks.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The ghosts at `c8`: `n`, `level`, `first` (RCX, RSI, RDX at the entry). -/
def σE8 : List (Nat × Sym) := [(20, .var 2), (21, .var 4), (22, .var 3), (42, .load 1 256 8)]

/-- The ghosts at `c2`: `n`, `level`. -/
def σE2 : List (Nat × Sym) := [(20, .var 2), (21, .var 4), (42, .load 1 256 8)]

theorem eE8_ok : edgeOkF 18 σE8 entry c8 2 wEntry.S0 limF = true := by decide +kernel
theorem eE8_cov : (entry.dirty ++ limF).all (covered σE8 [] entry c8) = true := by decide +kernel
theorem eE8_ww : writesWithin wEntry.S0 limF = true := by decide +kernel
theorem eE2_ok : edgeOkF 18 σE2 entry c2 2 wEntry.S1 limF = true := by decide +kernel
theorem eE2_cov : (entry.dirty ++ limF).all (covered σE2 [] entry c2) = true := by decide +kernel
theorem eE2_ww : writesWithin wEntry.S1 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
