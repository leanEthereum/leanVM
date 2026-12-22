module

public import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate.Names
public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate.Names
public meta import Kraken.AArch64.Syntax
public meta import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcVmArm/Code/Vm/ProgramEvaluate.lean`

Written by `Proofs/lean_vm_asm/ingest/wrappers.sh`. `ingest_arm_vm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm_vm "NativeRustcVmArm" "NativeRustcVmArm/Code/Vm/ProgramEvaluate.lean"
