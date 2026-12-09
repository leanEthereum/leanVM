module

public import Elf.X64.Sym
public import NativeRustcX64.WotsLeaf.Frame
public meta import NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# `wots_leaf`'s leaf blocks, run by the symbolic executor (x86-64)

The symbolic states the leaf's proof starts blocks from and the executor's results (`run_*`),
for `b42` to `b50` and the epilogue `b40`. The frame is region 0 (RSP `ptr 0 0`), the pushes' slots
region 1, the GOT slots of `memcpy` and `memset` regions 2 and 3; `outS` adds the output (91
bytes) as region 4.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

/-- Block `b42`: R12 `memcpy`. -/
def startS : SState := Run.frameState [(.r12, .label "memcpy")]

/-- Block `b43`: R12 `memcpy`, RBX the copy of the ends. -/
def addrS : SState := Run.frameState [(.r12, .label "memcpy"), (.rbx, .ptr 0 1048)]

/-- Blocks `b44` to `b48`: R15 the hasher too. -/
def leafS : SState :=
  Run.frameState [(.r12, .label "memcpy"), (.rbx, .ptr 0 1048), (.r15, .ptr 0 2344)]

/-- Block `b49`: RBX the copy of the digits, R12 `memcpy`. -/
def tailS : SState :=
  Run.frameState [(.r12, .label "memcpy"), (.rbx, .ptr 0 2344)]

/-- Block `b50`: R14 the output (region 4), the frame's regions as `frameState`. -/
def outS : SState :=
  Sym.init [frameRegion, 16, 8, 8, 91] [(.rsp, .ptr 0 0), (.r14, .ptr 4 0)] [] []
    Run.frameAliases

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
sym_block run_b48 := exec b48 startS
sym_block run_b49 := exec b49 tailS
sym_block run_b50 := exec b50 outS
sym_block run_b40 := exec b40 epiS

end NativeRustcX64.WotsLeafProof
