module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the claim

The walks from `cO` (`wO`, to `c13`) and from `c13` (`w13`): the flags' count the blocks' and the block's
index below it, to the swap of its flag (`cX`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wO := run code (jumpTable code) cuts cO.i cO.S
sym_walk w13 := run code (jumpTable code) cuts c13.i c13.S

end

end ProverAsm.Commit.X64.Absorb
