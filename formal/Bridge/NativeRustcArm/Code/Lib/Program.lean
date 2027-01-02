module

public import Bridge.NativeRustcArm.Code.Lib.Memcpy
public import Bridge.NativeRustcArm.Code.Lib.Memset
public import Bridge.NativeRustcArm.Code.Lib.Hash
public import Bridge.NativeRustcArm.Code.Lib.KeccakF
public import Bridge.NativeRustcArm.Code.Lib.Update
public import Bridge.NativeRustcArm.Code.Lib.Finalize
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code/Lib/Program.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code/Lib/Program.lean"
