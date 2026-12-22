module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the swap of the block's flag

The walk from `cX` (`wX`): the flag swapped to `1`, a panic if it was set; an uncut tree hashes the rows into
the tree (`LeafHasher::hash`, to `cU`); a cut tree divides the rows' bytes by the chunk's, 64-bit (`wD116`,
to `c28`) or 32-bit (its state at `c28` itself).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wX := run code (jumpTable code) cuts cX.i cX.S
sym_walk wD116 := run code (jumpTable code) cuts 117 (afterDiv wX.S4)

end

end ProverAsm.Commit.X64.Absorb
