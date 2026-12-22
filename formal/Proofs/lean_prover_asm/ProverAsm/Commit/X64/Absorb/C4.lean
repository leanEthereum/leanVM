module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the rows' count

The walk from `c4` (`w4`): the whole-rows assertion, the chunk, and for a cut tree the shape checks, whose
division by the chunk, 64-bit (`wD58`) or 32-bit (`wD144`), is continued to `c8`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk w4 := run code (jumpTable code) cuts c4.i c4.S
sym_walk wD58 := run code (jumpTable code) cuts 59 (afterDiv w4.S5)
sym_walk wD144 := run code (jumpTable code) cuts 145 (afterDiv w4.S4)

end

end ProverAsm.Commit.X64.Absorb
