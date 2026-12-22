module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the uncut tree's tail

The walk from `cU` (`wU`): `complete(0, first_leaf, n)`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wU := run code (jumpTable code) cuts cU.i cU.S

/-- The call of `complete(0, first_leaf, n)`: the builder (RDI), the level `0` (RSI), `first_leaf` (RDX), `n`
(RCX). -/
theorem wU_call_regs : wU.S0.reg .rdi = some (.ptr 1 0) ∧ wU.S0.reg .rsi = some (.lit 0) ∧
    wU.S0.reg .rdx = some (.var 4) ∧ wU.S0.reg .rcx = some (.var 20) ∧ wU.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel
theorem eC_ww : writesWithin wU.S0 limF = true := by decide +kernel
theorem eC_ok : callOk2 [] [] [] cU cC 3 wU.S0 limF [] [] = true := by decide +kernel
theorem eC_cov : (cU.dirty ++ limF ++ []).all (covered [] (exOf [] []) cU cC) = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
