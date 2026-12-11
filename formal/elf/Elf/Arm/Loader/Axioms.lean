module

public import Elf.Arm.Loader.File

/-!
# Axioms of the file theorem

Each theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open NativeRustcArm.Loader

/-- info: 'NativeRustcArm.Loader.holds_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms holds_of_slice

/-- info: 'NativeRustcArm.Loader.loaded_of_strictCodeOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loaded_of_strictCodeOk

/-- info: 'NativeRustcArm.Loader.strictCodeOk_of_verifyArmElf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictCodeOk_of_verifyArmElf

/-- info: 'NativeRustcArm.Loader.loaded_of_checkLinkedElfArm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loaded_of_checkLinkedElfArm

/-- info: 'NativeRustcArm.Loader.strictCodeOk_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictCodeOk_of_slices

/-- info: 'NativeRustcArm.Loader.table_of_strictRodataOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms table_of_strictRodataOk

/-- info: 'NativeRustcArm.Loader.strictRodataOk_of_verifyArmElf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictRodataOk_of_verifyArmElf

/-- info: 'NativeRustcArm.Loader.strictFileOk_of_verifyArmElf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictFileOk_of_verifyArmElf

/-- info: 'NativeRustcArm.Loader.strictRodataOk_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictRodataOk_of_slices
