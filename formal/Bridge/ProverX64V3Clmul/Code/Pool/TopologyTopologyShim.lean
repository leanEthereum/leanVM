module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<<std::sync::once::Once>::call_once_force<<std::sync::once_lock::OnceLock<parallel::topology::Topology>>::initialize<<std::sync::once_lock::OnceLock<parallel::topology::Topology>>::get_or_init<parallel::topology::default_topology>::{closure#0}, !>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(&std::sync::once::OnceState,)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Pool.TopologyTopologyShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Pool" "_RNSNvYNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockNtNtCsbEINLP2WzYj_8parallel8topology8TopologyE10initializeNCINvB1f_11get_or_initNvB1N_16default_topologyE0zE0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableB1P_" "TopologyTopologyShim" "TopologyTopologyShim"
