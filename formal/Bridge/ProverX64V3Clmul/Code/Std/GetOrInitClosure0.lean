module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sync::once_lock::OnceLock<std::thread::thread::Thread>>::initialize::<<std::sync::once_lock::OnceLock<std::thread::thread::Thread>>::get_or_init<<std::sync::once_lock::OnceLock<std::thread::thread::Thread>>::try_insert::{closure#0}>::{closure#0}, !>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.GetOrInitClosure0.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockNtNtNtB7_6thread6thread6ThreadE10initializeNCINvB2_11get_or_initNCNvB2_10try_insert0E0zECsbEINLP2WzYj_8parallel" "GetOrInitClosure0" "StdGetOrInitClosure0"
