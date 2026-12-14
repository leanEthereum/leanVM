module

public import Bridge.NativeRustcArm.Code
public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Mem.Memset
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public import NativeRustcArm.Hasher.Hash
public import NativeRustcArm.InlineTh.Model
public import NativeRustcArm.InlineTh.Final
public import NativeRustcArm.Sym.Test.Keccak
public import NativeRustcArm.Rodata
public import NativeRustcArm.Callees
public import NativeRustcArm.Xmss

/-!
# rustc's machine code for the shared functions and leanXMSS's verifier (AArch64)

The six shared functions meet their contracts wherever they are placed (`callees`), and the round
constants in rustc's data are Keccak's (`Common.rc_data`, `RcAt.of_table`). rustc's leanXMSS
verifier `xmss_verify` returns `LeanXmss.verifyWithKeccak` of its byte inputs
(`XmssVerifier.verify_correct`), also with every byte outside its stated regions unmapped
(`XmssVerifier.verify_confined`). Their axioms are pinned below.
-/

/-- info: 'NativeRustcArm.callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.callees

/-- info: 'NativeRustcArm.Common.rc_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.Common.rc_data

/-- info: 'NativeRustcArm.RcAt.of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.RcAt.of_table

/-- info: 'NativeRustcArm.XmssVerifier.verify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.XmssVerifier.verify_correct

/-- info: 'NativeRustcArm.XmssVerifier.verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.XmssVerifier.verify_confined
