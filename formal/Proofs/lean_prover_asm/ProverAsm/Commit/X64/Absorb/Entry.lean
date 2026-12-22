module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the entry

The walk from the entry (`wEntry`) to the rows' count's divisions, 64-bit (`wD27`) or 32-bit (`wD33`),
each continued to `c4` from the state `step_div` leaves.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wD27 := run code (jumpTable code) cuts 28 (afterDiv wEntry.S2)
sym_walk wD33 := run code (jumpTable code) cuts 34 (afterDiv wEntry.S1)

end

end ProverAsm.Commit.X64.Absorb
