module

public import Elf.X64.Sym
public import NativeRustcX64.WotsLeaf.ChainExec
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.ChainExec

/-!
# `wots_leaf`'s `b8`, run in the step's regions
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

/-- At `b8`, in the step's regions. -/
def s8S : SState := frameStateS []

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b8S := exec b8 s8S

end NativeRustcX64.WotsLeafProof
