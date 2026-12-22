module

public import ProverAsm.Commit.X64.LeafHash.Head
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.LeafHash.Basic
public meta import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash

/-!
# `LeafHasher::hash`: the `Staged` arm's loop
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

set_option Elab.async false

sym_walk wL := run code (jumpTable code) (180 :: panics) cutL.i cutL.S
sym_walk wLa := run code (jumpTable code) [180] 179 (dvS wL.S0 57 46)
sym_walk wLb := run code (jumpTable code) [180] 173 (dvS wL.S1 57 46)
sym_walk wX := run code (jumpTable code) (207 :: 257 :: panics) cutX.i cutX.S
sym_walk wI := run code (jumpTable code) [] cutI.i cutI.S
sym_walk wM1 := run code (jumpTable code) [] cutM1.i cutM1.S
sym_walk wM2 := run code (jumpTable code) (207 :: 257 :: panics) cutM2.i cutM2.S
sym_walk wR := run code (jumpTable code) (257 :: panics) cutR.i cutR.S
sym_walk wC := run code (jumpTable code) panics cutC.i cutC.S
sym_walk wH := run code (jumpTable code) (152 :: panics) cutH.i cutH.S

end ProverAsm.Commit.X64.LeafHash
