module

public import NativeRustcX64.XmssVerify.Fold.State
public import Elf.X64.Sym
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Fold.State

/-!
# The fold's blocks, run by the symbolic executor (x86-64)

`b62` from the loop head (`headS`), `b63` to `b67` between the calls (`hashS`), the loop's test
`b68` and the comparison `b69` (`tailS`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b62 := exec b62 headS
sym_block run_b63 := exec b63 hashS
sym_block run_b64 := exec b64 hashS
sym_block run_b65 := exec b65 hashS
sym_block run_b66 := exec b66 hashS
sym_block run_b67 := exec b67 hashS
sym_block run_b68 := exec b68 tailS
sym_block run_b69 := exec b69 tailS

end NativeRustcX64.XmssVerifyProof.Fold
