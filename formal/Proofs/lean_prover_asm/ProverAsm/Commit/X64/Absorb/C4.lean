module

public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.AccRo
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the rows' count

The walk from `c4` (`w4`): the whole-rows assertion, the chunk, and for a cut tree the shape checks, whose
division by the chunk, 64-bit (`wD58`) or 32-bit (`wD144`), is continued to `c8`; the panics' blocks
(`w4P*`, `wD*P`); the checks of the three edges to `c8`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk w4 := run code (jumpTable code) cuts c4.i c4.S
sym_walk wD58 := run code (jumpTable code) cuts 59 (afterDiv 40 41 w4.S5)
sym_walk wD144 := run code (jumpTable code) cuts 145 (afterDiv 40 41 w4.S4)
sym_walk w4P279 := run code (jumpTable code) cuts 279 w4.S0
sym_walk w4P308 := run code (jumpTable code) cuts 308 w4.S2
sym_walk w4P147 := run code (jumpTable code) cuts 147 w4.S3
sym_walk wD58P := run code (jumpTable code) cuts 147 wD58.S0
sym_walk wD144P := run code (jumpTable code) cuts 147 wD144.S0

/-- The walks re-run with the builder (region 1) read-only have the same leaves: they store to none of it. -/
theorem w4Ro : runRo code (jumpTable code) cuts c4.i c4.S [1, 2] = run code (jumpTable code) cuts c4.i c4.S := by
  rw [w4]; decide +kernel
theorem wD58Ro : runRo code (jumpTable code) cuts 59 (afterDiv 40 41 w4.S5) [1, 2] = run code (jumpTable code) cuts 59 (afterDiv 40 41 w4.S5) := by
  rw [wD58]; decide +kernel
theorem wD144Ro : runRo code (jumpTable code) cuts 145 (afterDiv 40 41 w4.S4) [1, 2] = run code (jumpTable code) cuts 145 (afterDiv 40 41 w4.S4) := by
  rw [wD144]; decide +kernel
theorem w4P279Ro : runRo code (jumpTable code) cuts 279 w4.S0 [1, 2] = run code (jumpTable code) cuts 279 w4.S0 := by
  rw [w4P279]; decide +kernel
theorem w4P308Ro : runRo code (jumpTable code) cuts 308 w4.S2 [1, 2] = run code (jumpTable code) cuts 308 w4.S2 := by
  rw [w4P308]; decide +kernel
theorem w4P147Ro : runRo code (jumpTable code) cuts 147 w4.S3 [1, 2] = run code (jumpTable code) cuts 147 w4.S3 := by
  rw [w4P147]; decide +kernel
theorem wD58PRo : runRo code (jumpTable code) cuts 147 wD58.S0 [1, 2] = run code (jumpTable code) cuts 147 wD58.S0 := by
  rw [wD58P]; decide +kernel
theorem wD144PRo : runRo code (jumpTable code) cuts 147 wD144.S0 [1, 2] = run code (jumpTable code) cuts 147 wD144.S0 := by
  rw [wD144P]; decide +kernel

/-- The divisions by the chunk. -/
theorem code58 : code[58]? = some (divDir .W64 .r10) := by decide +kernel
theorem code144 : code[144]? = some (divDir .W32 .r10) := by decide +kernel

theorem c4_free40 : stFree (some 40) c4.S = true := by decide +kernel
theorem c4_free41 : stFree (some 41) c4.S = true := by decide +kernel

/-- The panics' states do not read the return address. -/
theorem w4_noRet : stFree none w4.S0 = true ∧ stFree none w4.S2 = true ∧ stFree none w4.S3 = true ∧
    stFree none wD58.S0 = true ∧ stFree none wD144.S0 = true := by decide +kernel

/-- The divisions' operands: `n` (its low half, 32-bit) by the chunk, RDX zero. -/
theorem w4_144_regs : w4.S4.reg .rax = some (.un .trunc .W32 (.var 20)) ∧ w4.S4.reg .rdx = some (.lit 0) ∧
    w4.S4.reg .r10 = some (.ite (.cmp .ult .W64 (.var 20) (.lit 256)) (.var 20) (.lit 256)) := by decide +kernel
theorem w4_58_regs : w4.S5.reg .rax = some (.var 20) ∧ w4.S5.reg .rdx = some (.lit 0) ∧
    w4.S5.reg .r10 = some (.ite (.cmp .ult .W64 (.var 20) (.lit 256)) (.var 20) (.lit 256)) := by decide +kernel

/-- The ghost at `c8`: the chunk `min(n, 256)`. -/
def σ8 : List (Nat × Sym) := [(23, .ite (.cmp .ult .W64 (.var 20) (.lit 256)) (.var 20) (.lit 256))]

theorem e4_ok : edgeOkF 18 σ8 c4 c8 3 w4.S1 limF = true := by decide +kernel
theorem e4_ww : writesWithin w4.S1 limF = true := by decide +kernel
theorem e58_ok : edgeOkF 18 σ8 c4 c8 3 wD58.S0 limF = true := by decide +kernel
theorem e58_ww : writesWithin wD58.S0 limF = true := by decide +kernel
theorem e144_ok : edgeOkF 18 σ8 c4 c8 3 wD144.S0 limF = true := by decide +kernel
theorem e144_ww : writesWithin wD144.S0 limF = true := by decide +kernel
theorem e8_cov : (c4.dirty ++ limF).all (covered σ8 [] c4 c8) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
