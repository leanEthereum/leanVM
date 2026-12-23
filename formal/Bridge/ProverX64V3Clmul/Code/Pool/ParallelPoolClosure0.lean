module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sync::once_lock::OnceLock<&parallel::Pool>>::initialize::<<std::sync::once_lock::OnceLock<&parallel::Pool>>::get_or_init<parallel::pool::{closure#0}>::{closure#0}, !>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Pool.ParallelPoolClosure0.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Pool" "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockRNtCsbEINLP2WzYj_8parallel4PoolE10initializeNCINvB2_11get_or_initNCNvBW_4pool0E0zEBW_" "ParallelPoolClosure0" "ParallelPoolClosure0"
