module

public import Bridge.NativeRustcArm.Code.Common.Program
public import Bridge.NativeRustcArm.Code.Xmss.Offsets
public import Bridge.NativeRustcArm.Code.Xmss.Labels
public import Bridge.NativeRustcArm.Code.Sphincs.Offsets
public import Bridge.NativeRustcArm.Code.Sphincs.Labels
public meta import Bridge.NativeRustcArm.Code.Common.Program
public meta import Bridge.NativeRustcArm.Code.Xmss.Offsets
public meta import Bridge.NativeRustcArm.Code.Xmss.Labels
public meta import Bridge.NativeRustcArm.Code.Sphincs.Offsets
public meta import Bridge.NativeRustcArm.Code.Sphincs.Labels
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code.lean"
