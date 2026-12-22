module

public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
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

/-- The call of `LeafHasher::hash`: the hasher (the builder, RDI), the rows (RSI, RDX bytes), the leaves'
slots (RCX: the nodes' buffer plus `32 * first`, through the flat start of the cut), their count (R8). -/
theorem wS_call_regs : wS.S0.reg .rdi = some (.ptr 1 0) ∧ wS.S0.reg .rsi = some (.var 3) ∧
    wS.S0.reg .rdx = some (.var 21) ∧ wS.S0.reg .r8 = some (.var 20) ∧ wS.S0.reg .rsp = some (.ptr 0 0) ∧
    wS.S0.reg .rcx = some (.bin .add .W64 (.bin .add .W64 (.load 1 248 8) (.bin .shl .W64
      (.bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (.load 1 256 8) (.load 1 256 8))
        (.un (.zext .W8) .W32 (.load 1 264 1))) (.bin .add .W64 (.load 1 256 8) (.load 1 256 8))) (.lit 5)))
      (.bin .shl .W64 (.var 4) (.lit 5))) := by decide +kernel
theorem eU_ww : writesWithin wS.S0 limF = true := by decide +kernel
theorem eU_ok : callOk2 [] [] [] cS cU 3 wS.S0 limF [] [] = true := by decide +kernel
theorem eU_cov : (cS.dirty ++ limF ++ []).all (covered [] (exOf [] []) cS cU) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
