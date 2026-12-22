module

public import Bridge.NativeRustcArm.Code.Common.Memcpy
public import Bridge.NativeRustcArm.Code.Common.Memset
public import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public import Bridge.NativeRustcArm.Code.Common.KeccakF
public import Bridge.NativeRustcArm.Code.Common.Hash
public import Bridge.NativeRustcArm.Code.Common.Update
public import Bridge.NativeRustcArm.Code.Common.Finalize
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public import Bridge.NativeRustcArm.Code.Sphincs.TreeFold
public meta import Bridge.NativeRustcArm.Code.Common.Memcpy
public meta import Bridge.NativeRustcArm.Code.Common.Memset
public meta import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public meta import Bridge.NativeRustcArm.Code.Common.KeccakF
public meta import Bridge.NativeRustcArm.Code.Common.Hash
public meta import Bridge.NativeRustcArm.Code.Common.Update
public meta import Bridge.NativeRustcArm.Code.Common.Finalize
public meta import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import Bridge.NativeRustcArm.Code.Sphincs.TreeFold
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `NativeRustcArm/Code/Sphincs.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_arm` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_arm "NativeRustcArm" "NativeRustcArm/Code/Sphincs.lean"
