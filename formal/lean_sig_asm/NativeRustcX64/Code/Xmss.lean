module

public import NativeRustcX64.Code.Common.Memcpy
public import NativeRustcX64.Code.Common.Memset
public import NativeRustcX64.Code.Xmss.XmssVerify
public import NativeRustcX64.Code.Common.KeccakF
public import NativeRustcX64.Code.Common.Hash
public import NativeRustcX64.Code.Common.Update
public import NativeRustcX64.Code.Common.Finalize
public meta import RustcIngest.X64

/-!
# Ingested rustc code: `NativeRustcX64/Code/Xmss.lean`

Written by `rustc/ingest/wrappers.sh`. `ingest_x64` elaborates this module's declarations from
committed rustc assembly. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64 "NativeRustcX64" "NativeRustcX64/Code/Xmss.lean"
