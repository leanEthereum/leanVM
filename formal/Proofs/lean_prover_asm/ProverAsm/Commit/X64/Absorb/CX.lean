module

public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Step1
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the swap of the block's flag

The swap at `cX` is one instruction, one machine step (`At2.step1_at`) to `cXs`, its symbolic state `sXs`:
the flag written with CL's `1`, RCX the old flag merged into CL (ghost 48, `σXs`). The walk from `cXs`
(`wXs`): a panic if the flag was set (`wXsP303`), else to `cS`. The walk
from `cS` (`wS`): an uncut tree hashes the rows into the tree (`LeafHasher::hash`, to `cU`); a cut tree
divides the rows' bytes by the chunk's, 64-bit (`wD116`, to `c28`) or 32-bit (its state at `c28` itself), or
panics on a zero chunk (`wSP313`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

/-- The swap's writes: the frame and the flag, region 3. -/
def limX : List (Nat × Nat × Nat) := limF ++ [(3, 0, 1)]

/-- The ghost at `cXs`: RCX after the swap, the old flag merged into CL. -/
def σXs : List (Nat × Sym) := [(48, .bin .merge .W8 (.var 28) (.load 3 0 1))]

/-- **The swap**: one instruction the symbolic executor steps, falling through to `cXs`, writing CL to the
flag and only within `limX`. -/
theorem sXs_ok : ((stepAt code cX.i cX.S).all fun S => edgeOkF 18 σXs cX cXs 3 S limX &&
    writesWithin S limX && decide (S.mem = [⟨3, 0, 1, .var 28⟩])) = true := by decide +kernel

theorem sXs_some : (stepAt code cX.i cX.S).isSome = true := by decide +kernel

theorem eXs_cov : (cX.dirty ++ limF).all (covered σXs [] cX cXs) = true := by decide +kernel

sym_walk wXs := run code (jumpTable code) cuts cXs.i cXs.S
sym_walk wXsP303 := run code (jumpTable code) cuts 303 wXs.S0
sym_walk wS := run code (jumpTable code) cuts cS.i cS.S
sym_walk wD116 := run code (jumpTable code) cuts 117 (afterDiv 40 41 wS.S3)
sym_walk wSP313 := run code (jumpTable code) cuts 313 wS.S1

theorem wXs_noRet : stFree none wXs.S0 = true := by decide +kernel

theorem eS_ok : edgeOkF 18 [] cXs cS 3 wXs.S0 limF = true := by decide +kernel
theorem eS_ww : writesWithin wXs.S0 limF = true := by decide +kernel
theorem eS_cov : (cXs.dirty ++ limF).all (covered [] [] cXs cS) = true := by decide +kernel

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

/-- The panic of a zero chunk does not read the return address. -/
theorem wS_noRet : stFree none wS.S1 = true := by decide +kernel

/-- The divisions of the rows' bytes by the chunk's: RAX the rows' bytes (32-bit or 64-bit), RDX zero, R13 the
chunk's bytes (the row's bytes times the chunk). -/
theorem wS_div_regs : wS.S2.reg .rax = some (.un .trunc .W32 (.var 21)) ∧ wS.S2.reg .rdx = some (.lit 0) ∧
    wS.S3.reg .rax = some (.var 21) ∧ wS.S3.reg .rdx = some (.lit 0) ∧
    wS.S2.reg .r13 = some (.bin .mul .W64 (.load 1 8 8) (.var 23)) ∧
    wS.S3.reg .r13 = some (.bin .mul .W64 (.load 1 8 8) (.var 23)) := by decide +kernel
theorem code155 : code[155]? = some (divDir .W32 .r13) := by decide +kernel
theorem code116 : code[116]? = some (divDir .W64 .r13) := by decide +kernel
theorem cS_free40 : stFree (some 40) cS.S = true := by decide +kernel
theorem cS_free41 : stFree (some 41) cS.S = true := by decide +kernel

/-- The ghosts at `c28`: the cut's low six bits (30), the chunk's bytes (31), the cut (32). -/
def σ28 : List (Nat × Sym) :=
  [(30, .bin .and .W32 (.un .trunc .W32 (.load 1 320 8)) (.lit 63)), (31, .bin .mul .W64 (.load 1 8 8) (.var 23)),
    (32, .load 1 320 8)]
theorem e155_ok : edgeOkF 18 σ28 cS c28 3 (afterDiv 40 41 wS.S2) limF = true := by decide +kernel
theorem e155_ww : writesWithin (afterDiv 40 41 wS.S2) limF = true := by decide +kernel
theorem e116_ok : edgeOkF 18 σ28 cS c28 3 wD116.S0 limF = true := by decide +kernel
theorem e116_ww : writesWithin wD116.S0 limF = true := by decide +kernel
theorem e28_cov : (cS.dirty ++ limF).all (covered σ28 [] cS c28) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
