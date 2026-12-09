module

public import NativeRustcX64.Code.Common.Program
public import NativeRustcX64.Code.Xmss.Offsets
public import NativeRustcX64.Code.Xmss.Labels
public import NativeRustcX64.Code.Sphincs.Offsets
public import NativeRustcX64.Code.Sphincs.Labels
public meta import RustcIngest.X64

/-!
# Ingested rustc code: `NativeRustcX64/Code.lean`

Written by `rustc/ingest/wrappers.sh`. `ingest_x64` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64 "NativeRustcX64" "NativeRustcX64/Code.lean"
