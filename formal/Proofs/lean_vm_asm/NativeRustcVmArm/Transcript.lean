module

public import NativeRustcVmArm.Transcript.DuplexInput
public import NativeRustcVmArm.Transcript.Duplex
public import NativeRustcVmArm.Transcript.Absorb
public import NativeRustcVmArm.Transcript.Squeeze
public import NativeRustcVmArm.Transcript.AbsorbNonce
public import NativeRustcVmArm.Transcript.NextScalar
public import NativeRustcVmArm.Transcript.BackDigest
public import NativeRustcVmArm.Transcript.ReadScalar
public import NativeRustcVmArm.Transcript.ReadScalars
public import NativeRustcVmArm.Transcript.SampleChallenges
public import NativeRustcVmArm.Transcript.Grind
public import NativeRustcVmArm.Transcript.ReadDigest
public import NativeRustcVmArm.Transcript.ReadCommitment
public meta import Fast.NativeExperimentAxioms

/-!
# `transcript.rs`'s sponge and cursor functions on AArch64

The contracts (`NativeRustcVmArm.Spec.Transcript`) of the sponge's (`duplex_input`, `duplex`,
`absorb`, `squeeze`, `absorb_nonce`) and the transcript's functions (`next_scalar`, `back_digest`,
`read_scalar`, `read_scalars`, `sample_challenges`, `grind`, `read_digest`, `read_commitment`) met,
each given its callees' contracts; their axioms checked below.
-/

/-- info: 'NativeRustcVmArm.Transcript.DuplexInput.duplexInput_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.DuplexInput.duplexInput_spec

/-- info: 'NativeRustcVmArm.Transcript.Duplex.duplex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.Duplex.duplex_spec

/-- info: 'NativeRustcVmArm.Transcript.Absorb.absorb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.Absorb.absorb_spec

/-- info: 'NativeRustcVmArm.Transcript.Squeeze.squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.Squeeze.squeeze_spec

/-- info: 'NativeRustcVmArm.Transcript.AbsorbNonce.absorbNonce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.AbsorbNonce.absorbNonce_spec

/-- info: 'NativeRustcVmArm.Transcript.NextScalar.nextScalar_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.NextScalar.nextScalar_spec

/-- info: 'NativeRustcVmArm.Transcript.BackDigest.backDigest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.BackDigest.backDigest_spec

/-- info: 'NativeRustcVmArm.Transcript.ReadScalar.readScalar_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.ReadScalar.readScalar_spec

/-- info: 'NativeRustcVmArm.Transcript.ReadScalars.readScalars_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.ReadScalars.readScalars_spec

/-- info: 'NativeRustcVmArm.Transcript.SampleChallenges.sampleChallenges_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.SampleChallenges.sampleChallenges_spec

/-- info: 'NativeRustcVmArm.Transcript.Grind.grind_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.Grind.grind_spec

/-- info: 'NativeRustcVmArm.Transcript.ReadDigest.readDigest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.ReadDigest.readDigest_spec

/-- info: 'NativeRustcVmArm.Transcript.ReadCommitment.readCommitment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms NativeRustcVmArm.Transcript.ReadCommitment.readCommitment_spec
