module

public import Elf.X64.Sym
public import NativeRustcX64.WotsLeaf.Calls
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Basic

/-!
# `wots_leaf`'s encoding blocks, run by the symbolic executor (x86-64)

The symbolic states the encoding's proof starts blocks from and the executor's results (`run_*`).
`entryS`: the entry (RSP at the frame's offset 2072, RSI, RDX, RCX the seed, key and message in
regions 4, 5, 6).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

/-- The frame, the 16 slots below it, the GOT slots of `memcpy` and `memset`. -/
def frameSizes : List Nat := [frameRegion, 16, 8, 8]

/-- At the entry: the frame (RSP its offset 2072), and the seed, key and message. -/
def entryS : SState :=
  Sym.init (frameSizes ++ [18, 24, 18])
    [(.rsp, .ptr 0 2072), (.rsi, .ptr 4 0), (.rdx, .ptr 5 0), (.rcx, .ptr 6 0)] [] []
    Run.frameAliases

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS

end NativeRustcX64.WotsLeafProof
