module

public import NativeRustcVmX64.Keccak.KeccakF
public import NativeRustcVmX64.Keccak.HashPair
public import NativeRustcVmX64.Keccak.WordsHash
public meta import Fast.NativeExperimentAxioms

/-!
# The Keccak functions of `leanvm_verify`'s x86-64 program

`keccak_f`, `hash_pair` and `keccak256_words::<hash_words's closure>` meet their contracts
(`NativeRustcVmX64.keccakF_spec`, `NativeRustcVmX64.HashPairRun.hashPair_spec`,
`NativeRustcVmX64.WordsHash.keccak256WordsHash_spec`; statements in
`NativeRustcVmX64/Spec/Keccak.lean`), with Lean's three axioms and, in this draft, native decision axioms.
-/

/--
info: 'NativeRustcVmX64.keccakF_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcVmX64.keccakF_spec

/--
info: 'NativeRustcVmX64.HashPairRun.hashPair_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcVmX64.HashPairRun.hashPair_spec

/--
info: 'NativeRustcVmX64.WordsHash.keccak256WordsHash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print_experiment_axioms NativeRustcVmX64.WordsHash.keccak256WordsHash_spec
