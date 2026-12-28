module

public import NativeRustcVmX64.Transcript.DuplexInput
public import NativeRustcVmX64.Transcript.Duplex
public import NativeRustcVmX64.Transcript.Absorb
public import NativeRustcVmX64.Transcript.Squeeze
public import NativeRustcVmX64.Transcript.AbsorbNonce
public import NativeRustcVmX64.Transcript.NextScalar
public import NativeRustcVmX64.Transcript.BackDigest
public import NativeRustcVmX64.Transcript.ReadDigest
public import NativeRustcVmX64.Transcript.ReadScalar
public import NativeRustcVmX64.Transcript.ReadScalars
public import NativeRustcVmX64.Transcript.SampleChallenges
public import NativeRustcVmX64.Transcript.Grind
public import NativeRustcVmX64.Transcript.ReadCommitment

/-!
# `transcript.rs`'s sponge and cursors on x86-64

The x86-64 sponge and transcript functions meet the contracts in `NativeRustcVmX64.Spec.Transcript`.
The build fails if any of their axiom footprints grows beyond Lean's three standard axioms.
-/

/-- info: 'NativeRustcVmX64.Transcript.DuplexInput.duplexInput_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.DuplexInput.duplexInput_spec

/-- info: 'NativeRustcVmX64.Transcript.Duplex.duplex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.Duplex.duplex_spec

/-- info: 'NativeRustcVmX64.Transcript.Absorb.absorb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.Absorb.absorb_spec

/-- info: 'NativeRustcVmX64.Transcript.Squeeze.squeeze_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.Squeeze.squeeze_spec

/-- info: 'NativeRustcVmX64.Transcript.AbsorbNonce.absorbNonce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.AbsorbNonce.absorbNonce_spec

/-- info: 'NativeRustcVmX64.Transcript.NextScalar.nextScalar_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.NextScalar.nextScalar_spec

/-- info: 'NativeRustcVmX64.Transcript.BackDigest.backDigest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.BackDigest.backDigest_spec

/-- info: 'NativeRustcVmX64.Transcript.ReadScalar.readScalar_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.ReadScalar.readScalar_spec

/-- info: 'NativeRustcVmX64.Transcript.ReadScalars.readScalars_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.ReadScalars.readScalars_spec

/-- info: 'NativeRustcVmX64.Transcript.SampleChallenges.sampleChallenges_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.SampleChallenges.sampleChallenges_spec

/-- info: 'NativeRustcVmX64.Transcript.Grind.grind_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.Grind.grind_spec

/-- info: 'NativeRustcVmX64.Transcript.ReadDigest.readDigest_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.ReadDigest.readDigest_spec

/-- info: 'NativeRustcVmX64.Transcript.ReadCommitment.readCommitment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcVmX64.Transcript.ReadCommitment.readCommitment_spec
