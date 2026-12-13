module

public import Elf.X64.Sym
public import NativeRustcX64.WotsLeaf.Frame
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# `wots_leaf`'s leaf blocks, run by the symbolic executor (x86-64)

The symbolic states the leaf's proof starts blocks from and the executor's results (`run_*`),
for `b41` to `b47` and the epilogue `b39`. The frame is region 0 (RSP `ptr 0 0`), the pushes' slots
region 1, the GOT slots of `memcpy` and `memset` regions 2 and 3; `outS` has the frame, the slots
and the output (55 bytes) as region 2.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

/-- Block `b41`: nothing known. -/
def startS : SState := Run.frameState []

/-- Block `b42`: RBX the copy of the ends. -/
def addrS : SState := Run.frameState [(.rbx, .ptr 0 328)]

/-- Blocks `b43` to `b46`: R15 the hasher too. -/
def leafS : SState :=
  Run.frameState [(.rbx, .ptr 0 328), (.r15, .ptr 0 1376)]

/-- Block `b47`: the frame, the slots and the output (region 2), whose address is the frame's
word at `184`. -/
def outS : SState :=
  Sym.init [frameRegion, 16, 55] [(.rsp, .ptr 0 0)] [] []
    (Run.frameAliases ++ [(.load 0 184 8, 2, 0)])

/-- The epilogue `b39`: the frame alone. -/
def epiS : SState := Sym.init [frameRegion] [(.rsp, .ptr 0 0)] [] [] []

end

set_option Elab.async false

sym_block run_b41 := exec b41 startS
sym_block run_b42 := exec b42 addrS
sym_block run_b43 := exec b43 leafS
sym_block run_b44 := exec b44 leafS
sym_block run_b45 := exec b45 leafS
sym_block run_b46 := exec b46 leafS
sym_block run_b47 := exec b47 outS
sym_block run_b39 := exec b39 epiS

end NativeRustcX64.WotsLeafProof
