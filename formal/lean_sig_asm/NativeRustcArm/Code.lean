module

public import NativeRustcArm.Code.Common.Program
public import NativeRustcArm.Code.Xmss.Offsets
public import NativeRustcArm.Code.Xmss.Labels
public import NativeRustcArm.Code.Sphincs.Offsets
public import NativeRustcArm.Code.Sphincs.Labels
public meta import RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code.lean`

Written by `rustc/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code.lean"
