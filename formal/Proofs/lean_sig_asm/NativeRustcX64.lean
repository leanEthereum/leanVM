module

public import Bridge.NativeRustcX64.Code
public import NativeRustcX64.Mem.Memcpy
public import NativeRustcX64.Mem.Memset
public import NativeRustcX64.KeccakF.Spec
public import NativeRustcX64.Hasher.Update
public import NativeRustcX64.Hasher.Finalize
public import NativeRustcX64.Hasher.Hash
public import NativeRustcX64.InlineTh.Model
public import NativeRustcX64.InlineTh.Final
public import NativeRustcX64.Sym.Test.Keccak
public import NativeRustcX64.Rodata
public import NativeRustcX64.Callees
public import NativeRustcX64.Xmss

/-!
# rustc's machine code for the shared functions and leanXMSS's verifier (x86-64)

The six shared functions meet their contracts wherever they are placed (`callees`), and keep the
vector registers and the direction flag (`callees_keepZmmsDf`); the round constants in rustc's data
are Keccak's (`Common.rc_data`, `RcAt.of_table`). rustc's leanXMSS verifier `xmss_verify` returns
`LeanXmss.verifyWithKeccak` of its byte inputs (`XmssVerifier.verify_correct`), also with every byte
outside its stated regions unmapped (`XmssVerifier.verify_confined`). Their axioms are pinned below.
-/

/-- info: 'NativeRustcX64.callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.callees

/-- info: 'NativeRustcX64.Common.rc_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Common.rc_data

/-- info: 'NativeRustcX64.RcAt.of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.RcAt.of_table

/-- info: 'NativeRustcX64.callees_keepZmmsDf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.callees_keepZmmsDf

/-- info: 'NativeRustcX64.XmssVerifier.verify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.XmssVerifier.verify_correct

/-- info: 'NativeRustcX64.XmssVerifier.verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.XmssVerifier.verify_confined
