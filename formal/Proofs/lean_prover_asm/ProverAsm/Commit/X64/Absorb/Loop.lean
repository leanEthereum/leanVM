module

public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Absorb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderAbsorb

/-!
# `MerkleBuilder::absorb`: the chunks' loop

The walks of the chunks' loop: its head (`wH`, `LeafHasher::hash` into the scratch), after it (`wL`, to the
climb), the climb's head (`wI`, `hash_many_from_state_uninit` of a level), after it (`wK`, the next level or
the tops' `memcpy`), after the `memcpy` (`wM`, the next chunk or `complete` of the tops).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb

set_option Elab.async false

@[expose] public section

sym_walk wH := run code (jumpTable code) cuts cH.i cH.S
sym_walk wL := run code (jumpTable code) cuts cL.i cL.S
sym_walk wI := run code (jumpTable code) cuts cI.i cI.S
sym_walk wK := run code (jumpTable code) cuts cK.i cK.S
sym_walk wM := run code (jumpTable code) cuts cM.i cM.S

end

end ProverAsm.Commit.X64.Absorb
