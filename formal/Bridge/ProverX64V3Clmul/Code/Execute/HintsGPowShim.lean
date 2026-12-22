module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<<std::sync::once::Once>::call_once_force<<std::sync::once_lock::OnceLock<(lean_vm_core_x86v3clmul::cpu::hints::GPow, primitives_x86v3clmul::field::gf2_64::F64)>>::initialize<<std::sync::once_lock::OnceLock<(lean_vm_core_x86v3clmul::cpu::hints::GPow, primitives_x86v3clmul::field::gf2_64::F64)>>::get_or_init<lean_vm_core_x86v3clmul::cpu::hints::bounded_dlog::{closure#0}>::{closure#0}, !>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(&std::sync::once::OnceState,)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Execute.HintsGPowShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Execute" "_RNSNvYNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtBd_4Once15call_once_forceNCINvMNtBf_9once_lockINtB1g_8OnceLockTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5hints4GPowNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EE10initializeNCINvB1f_11get_or_initNCNvB1O_12bounded_dlog0E0zE0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableB1S_" "HintsGPowShim" "HintsGPowShim"
