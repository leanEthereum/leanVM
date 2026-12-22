module

public import Bridge.NativeRustcX64.Code.Common.Program
public import Bridge.NativeRustcX64.Code.Xmss.Offsets
public import Bridge.NativeRustcX64.Code.Xmss.Labels
public import Bridge.NativeRustcX64.Code.Sphincs.Offsets
public import Bridge.NativeRustcX64.Code.Sphincs.Labels
public meta import Bridge.NativeRustcX64.Code.Common.Program
public meta import Bridge.NativeRustcX64.Code.Xmss.Offsets
public meta import Bridge.NativeRustcX64.Code.Xmss.Labels
public meta import Bridge.NativeRustcX64.Code.Sphincs.Offsets
public meta import Bridge.NativeRustcX64.Code.Sphincs.Labels
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `NativeRustcX64/Code.lean`

Written by `Proofs/lean_sig_asm/ingest/wrappers.sh`. `ingest_x64` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64 "NativeRustcX64" "NativeRustcX64/Code.lean"
