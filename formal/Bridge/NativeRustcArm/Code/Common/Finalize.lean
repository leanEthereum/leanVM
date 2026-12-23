module

public import Bridge.NativeRustcArm.Code.Common.Finalize.Names
public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.NativeRustcArm.Code.Common.Finalize.Names
public meta import Kraken.AArch64.Syntax
public meta import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code/Common/Finalize.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code/Common/Finalize.lean"
