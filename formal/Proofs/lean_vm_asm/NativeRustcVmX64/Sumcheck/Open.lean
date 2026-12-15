module

public import NativeRustcVmX64.Sumcheck.InsD
public import NativeRustcVmX64.Sumcheck.ClimbLevel

/-!
# `transcript.rs`'s opening functions on x86-64

The contracts of `NativeRustcVmX64.Spec.Sumcheck` for the Merkle openings met, each given its
callees' contracts; their axioms checked below.
-/

/-- info: 'NativeRustcVmX64.Sumcheck.InsD.insD_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Sumcheck.InsD.insD_spec

/-- info: 'NativeRustcVmX64.Sumcheck.ClimbLevel.climbLevel_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Sumcheck.ClimbLevel.climbLevel_spec
