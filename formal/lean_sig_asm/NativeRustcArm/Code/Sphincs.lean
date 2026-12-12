module

public import NativeRustcArm.Code.Common.Memcpy
public import NativeRustcArm.Code.Common.Memset
public import NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.Code.Common.KeccakF
public import NativeRustcArm.Code.Common.Hash
public import NativeRustcArm.Code.Common.Update
public import NativeRustcArm.Code.Common.Finalize
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.Code.Sphincs.TreeFold
public meta import RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code/Sphincs.lean`

Written by `rustc/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code/Sphincs.lean"
