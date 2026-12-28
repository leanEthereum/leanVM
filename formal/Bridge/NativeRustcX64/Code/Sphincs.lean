module

public import Bridge.NativeRustcX64.Code.Common.Memcpy
public import Bridge.NativeRustcX64.Code.Common.Memset
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public import Bridge.NativeRustcX64.Code.Common.KeccakF
public import Bridge.NativeRustcX64.Code.Common.Hash
public import Bridge.NativeRustcX64.Code.Common.Update
public import Bridge.NativeRustcX64.Code.Common.Finalize
public import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public import Bridge.NativeRustcX64.Code.Sphincs.TreeFold
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `NativeRustcX64/Code/Sphincs.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_x64` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64 "NativeRustcX64" "NativeRustcX64/Code/Sphincs.lean"
