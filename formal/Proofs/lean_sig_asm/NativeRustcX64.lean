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

/-!
# rustc's machine code for the Keccak and memory functions (x86-64)

The six functions of `Code/Lib/` meet their contracts wherever they are placed (`callees`), and
keep the vector registers and the direction flag (`callees_keepZmmsDf`); the round constants in
rustc's data are Keccak's (`Lib.rc_data`, `RcAt.of_table`). Their axioms are pinned below.
-/

/-- info: 'NativeRustcX64.callees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.callees

/-- info: 'NativeRustcX64.Lib.rc_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Lib.rc_data

/-- info: 'NativeRustcX64.RcAt.of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.RcAt.of_table

/-- info: 'NativeRustcX64.callees_keepZmmsDf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.callees_keepZmmsDf
