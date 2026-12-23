module

public import NativeRustcVmArm.Keccak.KeccakF
public import NativeRustcVmArm.Keccak.WordsHash
public import NativeRustcVmArm.Keccak.HashPair
public meta import Fast.NativeExperimentAxioms

/-!
# The Keccak functions of the leanVM verifier on AArch64

`keccak_f`, `keccak256_words::<hash_words's closure>` and `hash_pair` meet their contracts
(`NativeRustcVmArm/Spec/Keccak.lean`), with Lean's three axioms and, in this draft, native decision axioms.
-/

/-- info: 'NativeRustcVmArm.keccakF_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.keccakF_spec

/--
info: 'NativeRustcVmArm.keccak256WordsHash_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.keccak256WordsHash_spec

/-- info: 'NativeRustcVmArm.hashPair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.hashPair_spec
