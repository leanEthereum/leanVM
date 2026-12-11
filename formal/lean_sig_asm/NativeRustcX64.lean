module

public import NativeRustcX64.Mem.Memcpy
public import NativeRustcX64.Mem.Memset
public import NativeRustcX64.KeccakF.Spec
public import NativeRustcX64.Hasher.Update
public import NativeRustcX64.Hasher.Finalize
public import NativeRustcX64.Sphincs
public import NativeRustcX64.Rodata
public import NativeRustcX64.Callees

/-!
# The rustc-compiled leanSPHINCS verifier on x86-64

The deployed `lean_sphincs::verify`, compiled by the pinned rustc
(`rustc/build.sh`) to raw x86-64 assembly, ingested as Kraken programs (`NativeRustcX64.Code`,
`RustcIngest`, during elaboration from committed full assembly, checked against rustc's full
assembly by `rustc/ingest/faithful.sh`) and proved against
Kraken's semantics function by function: each function's contract (`NativeRustcX64.Spec`),
proved from its blocks run by the verified symbolic executor (`NativeRustcX64.Sym`) and its
callees' contracts. The loader hypothesis `GotAt` gives the reached symbols' addresses in their
ordinary-memory GOT slots, pairwise apart and apart from the stack and protected areas.
The build fails if an axiom footprint grows beyond Lean's three standard axioms.

The five shared functions meet their contracts wherever they are placed (`callees`), and keep the
vector registers and the direction flag (`callees_keepZmmsDf`); the round constants in rustc's data
are Keccak's (`Common.rc_data`, `RcAt.of_table`). Their axioms are pinned below.
-/

/-- info: 'NativeRustcX64.Mem.Memcpy.memcpy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Mem.Memcpy.memcpy_spec

/-- info: 'NativeRustcX64.Mem.Memset.memset_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Mem.Memset.memset_spec

/-- info: 'NativeRustcX64.keccakF_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.keccakF_spec

/-- info: 'NativeRustcX64.Hasher.Update.update_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Hasher.Update.update_spec

/-- info: 'NativeRustcX64.Hasher.Finalize.finalize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Hasher.Finalize.finalize_spec

/-- info: 'NativeRustcX64.SphincsVerifier.verify_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.SphincsVerifier.verify_correct

/-- info: 'NativeRustcX64.SphincsVerifier.verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.SphincsVerifier.verify_confined

/-- info: 'NativeRustcX64.Sphincs.lh_data' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcX64.Sphincs.lh_data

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
