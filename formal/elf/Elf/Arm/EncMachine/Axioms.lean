module

public import Elf.Arm.EncMachine.Sim

/-!
# Axioms of the A64 encoding theorems

Each theorem depends on `propext`, `Classical.choice` and `Quot.sound` only (`Encodes.det` on the
first and the last).
-/

open NativeRustcArm.Encoding NativeRustcArm.EncMachine

/-- info: 'NativeRustcArm.Encoding.decodeArmWord_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decodeArmWord_sound

/-- info: 'NativeRustcArm.Encoding.Encodes.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Encodes.det

/-- info: 'NativeRustcArm.EncMachine.step1_of_step1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step1_of_step1

/-- info: 'NativeRustcArm.EncMachine.run_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_of_run

/-- info: 'NativeRustcArm.EncMachine.run_of_loaded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NativeRustcArm.EncMachine.run_of_loaded

/-- info: 'NativeRustcArm.EncMachine.encodes_of_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encodes_of_match
