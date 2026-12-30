module

/-!
# The leanVM verifier's sizes

The sizes the end theorems of `leanvm_verify` name: the context's words, the working area's words
(`native_vm::WORK_WORDS`), and the stack `leanvm_verify` and its callees use below the entry stack
pointer on x86-64 (the proved frame bound). The AArch64 stack size is `stackSize` in
`VmAsm.Statement.Arm`. The proofs tie each to its definition in the model or the proofs by `rfl`
(`VmAsm.X64`).
-/

@[expose] public section

namespace VmAsm.Statement

/-- The words of `leanvm_verify`'s context: the proof's address and byte count, the prepared
program's address and word count, the public input's four words, the working area's address and
word count. -/
abbrev ctxWords : Nat := 10

/-- The words of the working area the verifier uses (`native_vm::WORK_WORDS`). -/
abbrev workWords : Nat := 100196

/-- The stack bytes `leanvm_verify` and its callees use below the entry RSP on x86-64. -/
abbrev leanvmStackSizeX64 : Nat := 18768

end VmAsm.Statement

end
