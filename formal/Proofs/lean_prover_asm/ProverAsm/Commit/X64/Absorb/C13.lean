module

public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the claim

The walks from `cO` (`wO`, to `c13`) and from `c13` (`w13`): the flags' count the blocks' and the block's
index below it, to the swap of its flag (`cX`); the panics' blocks (`w13P*`); the edges' checks.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wO := run code (jumpTable code) cuts cO.i cO.S
sym_walk w13 := run code (jumpTable code) cuts c13.i c13.S
sym_walk w13P296 := run code (jumpTable code) cuts 296 w13.S0
sym_walk w13P321 := run code (jumpTable code) cuts 321 w13.S1

theorem w13_noRet : stFree none w13.S0 = true ∧ stFree none w13.S1 = true := by decide +kernel

theorem eO13_ok : edgeOkF 18 [] cO c13 3 wO.S0 limF = true := by decide +kernel
theorem eO13_ww : writesWithin wO.S0 limF = true := by decide +kernel
theorem eO13_cov : (cO.dirty ++ limF).all (covered [] [] cO c13) = true := by decide +kernel

/-- The ghosts at `cX`: the flags' buffer, the block's index, CL `1`, the flag's address. -/
def σX : List (Nat × Sym) :=
  [(26, .load 1 288 8), (27, .bin .shr .W64 (.var 4) (.var 25)), (28, .bin .merge .W8 (.reg .rcx) (.lit 1)),
    (29, .bin .add .W64 (.load 1 288 8) (.bin .shr .W64 (.var 4) (.var 25)))]

theorem eX_ok : edgeOkF 18 σX c13 cX 3 w13.S2 limF = true := by decide +kernel
theorem eX_ww : writesWithin w13.S2 limF = true := by decide +kernel
theorem eX_cov : (c13.dirty ++ limF).all (covered σX [] c13 cX) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
