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

/-!
# rustc's machine code for the Keccak and memory functions (AArch64)

The six functions of `Code/Lib/` meet their contracts wherever they are placed (`callees`), and
the round constants in rustc's data are Keccak's (`Lib.rc_data`, `RcAt.of_table`). Their axioms
are pinned below.
-/

/-- info: 'NativeRustcArm.callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.callees

/-- info: 'NativeRustcArm.Lib.rc_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.Lib.rc_data

/-- info: 'NativeRustcArm.RcAt.of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.RcAt.of_table
