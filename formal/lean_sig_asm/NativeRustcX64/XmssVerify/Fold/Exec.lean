module

public import NativeRustcX64.XmssVerify.Fold.State
public import Elf.X64.Sym
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Fold.State

/-!
# The fold's blocks, run by the symbolic executor (x86-64)

`b54`, `b55` from `plainS`; the loop head `b56` from `levelS`; `b57` to `b59` from `hashS`, `b60`,
`b61` from `hashS13`; the loop's end `b62` and the comparison `b63` to `b81` from `plainS`.
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b54 := exec b54 plainS
sym_block run_b55 := exec b55 plainS
sym_block run_b56 := exec b56 levelS
sym_block run_b57 := exec b57 hashS
sym_block run_b58 := exec b58 hashS
sym_block run_b59 := exec b59 hashS
sym_block run_b60 := exec b60 hashS13
sym_block run_b61 := exec b61 hashS13
sym_block run_b62 := exec b62 plainS
sym_block run_b63 := exec b63 plainS
sym_block run_b64 := exec b64 plainS
sym_block run_b65 := exec b65 plainS
sym_block run_b66 := exec b66 plainS
sym_block run_b67 := exec b67 plainS
sym_block run_b68 := exec b68 plainS
sym_block run_b69 := exec b69 plainS
sym_block run_b70 := exec b70 plainS
sym_block run_b71 := exec b71 plainS
sym_block run_b72 := exec b72 plainS
sym_block run_b73 := exec b73 plainS
sym_block run_b74 := exec b74 plainS
sym_block run_b75 := exec b75 plainS
sym_block run_b76 := exec b76 plainS
sym_block run_b77 := exec b77 plainS
sym_block run_b78 := exec b78 plainS
sym_block run_b79 := exec b79 plainS
sym_block run_b80 := exec b80 plainS
sym_block run_b81 := exec b81 plainS

end NativeRustcX64.XmssVerifyProof.Fold
