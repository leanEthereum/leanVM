module

public import NativeRustcVmX64.Tables.TableWeights
public import NativeRustcVmX64.Tables.ColumnClaims
public import NativeRustcVmX64.Tables.TablePhase

/-!
# `tables.rs` on x86-64 (phase 4)

The contracts (`NativeRustcVmX64.Spec.Tables`) met: `Tables.TableWeights.table_weights_spec`,
`Tables.ColumnClaims.tableColumnClaims_spec`, `Tables.TablePhase.tablePhase_spec`.
Each depends on Lean's three axioms only (checked below).
-/

/--
info: 'NativeRustcVmX64.Tables.TableWeights.table_weights_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Tables.TableWeights.table_weights_spec

/--
info: 'NativeRustcVmX64.Tables.ColumnClaims.tableColumnClaims_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Tables.ColumnClaims.tableColumnClaims_spec

/--
info: 'NativeRustcVmX64.Tables.TablePhase.tablePhase_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Tables.TablePhase.tablePhase_spec
