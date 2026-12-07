module

public import NativeRustcArm.Code
public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Mem.Memset
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Hasher.Update
public import NativeRustcArm.Hasher.Finalize
public import NativeRustcArm.InlineTh.Model
public import NativeRustcArm.InlineTh.Final
public import NativeRustcArm.Sym.Test.Keccak
public import NativeRustcArm.Rodata
public import NativeRustcArm.Callees
public import NativeRustcArm.LayerRead
public import NativeRustcArm.WotsLeaf
public import NativeRustcArm.Xmss
public import NativeRustcArm.Sym.Test.Xmss

/-!
# rustc's machine code for the shared functions (AArch64)

The five shared functions meet their contracts wherever they are placed (`callees`), and the round
constants in rustc's data are Keccak's (`Common.rc_data`, `RcAt.of_table`). Their axioms are pinned
below.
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
