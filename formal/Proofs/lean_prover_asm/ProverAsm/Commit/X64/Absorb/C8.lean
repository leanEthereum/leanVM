module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the claim's checks

The walk from `c8` (`w8`): the block aligned, a power of two and inside the tree, the blocks' count, and the
flags initialized (to `c13`) or not (`OnceLock::initialize`, to `cO`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk w8 := run code (jumpTable code) cuts c8.i c8.S

end

end ProverAsm.Commit.X64.Absorb
