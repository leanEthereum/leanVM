module

public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the swap of the block's flag

The walk from `cX` (`wX`): the flag swapped to `1`, a panic if it was set (`wXP303`), else to `cS`. The walk
from `cS` (`wS`): an uncut tree hashes the rows into the tree (`LeafHasher::hash`, to `cU`); a cut tree
divides the rows' bytes by the chunk's, 64-bit (`wD116`, to `c28`) or 32-bit (its state at `c28` itself).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk wXP303 := run code (jumpTable code) cuts 303 wX.S0
sym_walk wS := run code (jumpTable code) cuts cS.i cS.S
sym_walk wD116 := run code (jumpTable code) cuts 117 (afterDiv wS.S3)

theorem wX_noRet : stFree none wX.S0 = true := by decide +kernel

/-- The swap's write: the flag, region 3. -/
def limX : List (Nat × Nat × Nat) := limF ++ [(3, 0, 1)]

theorem eS_ok : edgeOkF 18 [] cX cS 3 wX.S0 limX = true := by decide +kernel
theorem eS_ww : writesWithin wX.S0 limX = true := by decide +kernel
theorem eS_cov : (cX.dirty ++ limF).all (covered [] [] cX cS) = true := by decide +kernel
theorem wX_flag : wX.S0.mem = [⟨3, 0, 1, .var 28⟩] := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
