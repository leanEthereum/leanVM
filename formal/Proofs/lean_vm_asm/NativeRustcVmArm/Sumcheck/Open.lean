module

public import NativeRustcVmArm.Sumcheck.ClimbLevel
public import NativeRustcVmArm.Sumcheck.InsD
public import NativeRustcVmArm.Sumcheck.Leaf
public import NativeRustcVmArm.Sumcheck.RowsLeaf

/-!
# `transcript.rs`'s opening functions on AArch64

The contracts of `NativeRustcVmArm.Spec.Sumcheck` for the Merkle openings met, each given its
callees' contracts; their axioms checked below.
-/

/-- info: 'NativeRustcVmArm.Sumcheck.ClimbLevel.climbLevel_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.Sumcheck.ClimbLevel.climbLevel_spec

/-- info: 'NativeRustcVmArm.Sumcheck.InsD.insD_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.Sumcheck.InsD.insD_spec

/-- info: 'NativeRustcVmArm.Sumcheck.RowsLeaf.rowsLeaf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.Sumcheck.RowsLeaf.rowsLeaf_spec

/-- info: 'NativeRustcVmArm.Sumcheck.Leaf.keccak256WordsLeaf_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmArm.Sumcheck.Leaf.keccak256WordsLeaf_spec
