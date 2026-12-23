module

public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.AccRo
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the claim's checks

The walk from `c8` (`w8`): the block aligned, a power of two and inside the tree, the blocks' count, and the
flags initialized (to `c13`) or not (`OnceLock::initialize`, to `cO`); the panics' blocks (`w8P*`); the
checks of the call's edge to `cO` and of the edge to `c13`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk w8 := run code (jumpTable code) cuts c8.i c8.S
sym_walk w8P274a := run code (jumpTable code) cuts 274 w8.S0
sym_walk w8P274b := run code (jumpTable code) cuts 274 w8.S1
sym_walk w8P286 := run code (jumpTable code) cuts 286 w8.S2

/-- The walks re-run with the builder (region 1) read-only have the same leaves: they store to none of it. -/
theorem w8Ro : runRo code (jumpTable code) cuts c8.i c8.S [1, 2] = run code (jumpTable code) cuts c8.i c8.S := by
  rw [w8]; decide +kernel
theorem w8P274aRo : runRo code (jumpTable code) cuts 274 w8.S0 [1, 2] = run code (jumpTable code) cuts 274 w8.S0 := by
  rw [w8P274a]; decide +kernel
theorem w8P274bRo : runRo code (jumpTable code) cuts 274 w8.S1 [1, 2] = run code (jumpTable code) cuts 274 w8.S1 := by
  rw [w8P274b]; decide +kernel
theorem w8P286Ro : runRo code (jumpTable code) cuts 286 w8.S2 [1, 2] = run code (jumpTable code) cuts 286 w8.S2 := by
  rw [w8P286]; decide +kernel

/-- The panics' states do not read the return address. -/
theorem w8_noRet : stFree none w8.S0 = true ∧ stFree none w8.S1 = true ∧ stFree none w8.S2 = true := by
  decide +kernel

/-- The ghosts at `cO` and `c13`: the blocks' count `N >> tzcnt n` and `tzcnt n`. -/
def σO : List (Nat × Sym) :=
  [(24, .bin .shr .W64 (.load 1 312 8) (.un .ctz .W64 (.var 20))), (25, .un .ctz .W64 (.var 20))]

/-- The call of `OnceLock::initialize`: RDI the builder's `OnceLock`, RSI the blocks' count at `16(%rsp)`. -/
theorem w8_call_regs : w8.S3.reg .rdi = some (.ptr 1 288) ∧ w8.S3.reg .rsi = some (.ptr 0 24) ∧
    w8.S3.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem w8_count : ∀ t < 8, findWrite 0 (24 + t) w8.S3.mem =
    some (.bin .shr .W64 (.load 1 312 8) (.un .ctz .W64 (.var 20)), t) := by decide +kernel
theorem w8_call_ww : writesWithin w8.S3 limF = true := by decide +kernel
theorem eO_ok : callOk2 σO [] [] c8 cO 3 w8.S3 limF [(1, 288, 312)] [] = true := by decide +kernel
theorem eO_cov : (c8.dirty ++ limF ++ [(1, 288, 312)]).all (covered σO (exOf [] []) c8 cO) = true := by
  decide +kernel

theorem e13_ok : edgeOkF 18 σO c8 c13 3 w8.S4 limF = true := by decide +kernel
theorem e13_ww : writesWithin w8.S4 limF = true := by decide +kernel
theorem e13_cov : (c8.dirty ++ limF).all (covered σO [] c8 c13) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
