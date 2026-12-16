module

public import Elf.X64.Sym
public import NativeRustcX64.WotsLeaf.Frame
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# `wots_leaf`'s leaf blocks, run by the symbolic executor (x86-64)

The symbolic states the leaf's proof starts blocks from and the executor's results (`run_*`),
for `b42` to `b48` and the epilogue `b40`. The frame is region 0 (RSP `ptr 0 0`), the pushes' slots
region 1, the GOT slots of `memcpy` and `memset` regions 2 and 3; `outS` has the frame, the slots
and the output (61 bytes) as region 2.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

/-- Block `b42`: nothing known. -/
def startS : SState := Run.frameState []

/-- Block `b43`: RBX the copy of the ends. -/
def addrS : SState := Run.frameState [(.rbx, .ptr 0 528)]

/-- Blocks `b44` to `b47`: R15 the hasher too. -/
def leafS : SState :=
  Run.frameState [(.rbx, .ptr 0 528), (.r15, .ptr 0 1560)]

/-- Block `b48`: the frame, the slots and the output (region 2), whose address is the frame's
word at `184`. -/
def outS : SState :=
  Sym.init [frameRegion, 16, 61] [(.rsp, .ptr 0 0)] [] []
    (Run.frameAliases ++ [(.load 0 184 8, 2, 0)])

/-- The epilogue `b40`: the frame alone. -/
def epiS : SState := Sym.init [frameRegion] [(.rsp, .ptr 0 0)] [] [] []

end

set_option Elab.async false

sym_block run_b42 := exec b42 startS
sym_block run_b43 := exec b43 addrS
sym_block run_b44 := exec b44 leafS
sym_block run_b45 := exec b45 leafS
sym_block run_b46 := exec b46 leafS
sym_block run_b47 := exec b47 leafS
sym_block run_b48 := exec b48 outS
sym_block run_b40 := exec b40 epiS

end NativeRustcX64.WotsLeafProof
