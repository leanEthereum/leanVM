module

public import Elf.Arm.ByteMachine.Loaded

/-!
# Axioms of the byte machine theorems

Each theorem depends on `propext`, `Classical.choice` and `Quot.sound` only.
-/

open NativeRustcArm.ByteMachine

/-- info: 'NativeRustcArm.ByteMachine.relativize_decodeArmWord_labelIndep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms relativize_decodeArmWord_labelIndep

/-- info: 'NativeRustcArm.ByteMachine.armInstrMatches_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms armInstrMatches_sound

/-- info: 'NativeRustcArm.ByteMachine.matchArmProgram_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchArmProgram_sound

/-- info: 'NativeRustcArm.ByteMachine.matchArmProgram_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matchArmProgram_interp

/-- info: 'NativeRustcArm.ByteMachine.run_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_of_eventually

/-- info: 'NativeRustcArm.ByteMachine.run_of_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_of_loaded

/-- info: 'NativeRustcArm.ByteMachine.matchArmStrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.ByteMachine.matchArmStrict_iff

/-- info: 'NativeRustcArm.ByteMachine.matchArmStrict_of_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NativeRustcArm.ByteMachine.matchArmStrict_of_chunks
