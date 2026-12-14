module

public import NativeRustcX64.XmssVerify.Parse.State
public meta import Bridge.NativeRustcX64.Code.Xmss.XmssVerify.Part0
public meta import NativeRustcX64.XmssVerify.Parse.State

/-!
# The parse's blocks run by the executor (`b0` to `b3`, x86-64)
-/

namespace NativeRustcX64.XmssVerifyProof.Parse

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 turnS
sym_block run_b2 := exec b2 (sigS [(.rdx, .ptr 5 1318), (.rax, .ptr 5 1246), (.r13, .ptr 5 0)])
sym_block run_b3 := exec b3 (Run.frameState [(.rbx, .label "memcpy")])

end NativeRustcX64.XmssVerifyProof.Parse
