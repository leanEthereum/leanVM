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
# `MerkleBuilder::complete`: the outer loop's walk

The walk from `c8` (`w8`): `h = log2 max(n / 4, 1)` and `level + h`, then no climb (to `c12`) or the climb's
loop (to `c10`); the edges' checks.
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

set_option Elab.async false

@[expose] public section

sym_walk w8 := run code (jumpTable code) cuts c8.i c8.S

/-- The ghosts at `c12`: `h`, `level + h`. -/
def σ8_12 : List (Nat × Sym) := [(23, hSym), (24, lhSym)]

/-- The ghosts at `c10`: and `(2N) >> cut`, the climb's first level, node and count, the levels left, `2N`. -/
def σ8_10 : List (Nat × Sym) :=
  [(23, hSym), (24, lhSym), (25, aSym), (26, .var 21), (27, .var 22), (28, .var 20), (29, hSym), (30, twoNSym), (43, .load 1 248 8)]

theorem e8_12_ok : edgeOkF 18 σ8_12 c8 c12 2 w8.S0 limF = true := by decide +kernel
theorem e8_12_cov : (c8.dirty ++ limF).all (covered σ8_12 [] c8 c12) = true := by decide +kernel
theorem e8_12_ww : writesWithin w8.S0 limF = true := by decide +kernel
theorem e8_10_ok : edgeOkF 18 σ8_10 c8 c10 2 w8.S1 limF = true := by decide +kernel
theorem e8_10_cov : (c8.dirty ++ limF).all (covered σ8_10 [] c8 c10) = true := by decide +kernel
theorem e8_10_ww : writesWithin w8.S1 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Complete
