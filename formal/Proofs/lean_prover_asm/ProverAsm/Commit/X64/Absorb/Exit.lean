module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the epilogue

The walk from `cC` (`wC`), after `complete`: the frame popped and the return.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wC := run code (jumpTable code) cuts cC.i cC.S

theorem eR_ok : exitOk fsz cC.toCut wC.S0 (.var 16) limF = true := by decide +kernel
theorem eR_ww : writesWithin wC.S0 limF = true := by decide +kernel

end

end ProverAsm.Commit.X64.Absorb
