module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sync::once::Once>::call_once_force::<<std::sync::once_lock::OnceLock<[alloc::vec::Vec<verifier::field::K>; 2]>>::initialize<<std::sync::once_lock::OnceLock<[alloc::vec::Vec<verifier::field::K>; 2]>>::get_or_init<isa::program::g_pow::{closure#0}>::{closure#0}, !>::{closure#0}>::{closure#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Isa.FieldKClosure05.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Isa" "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockAINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCs2L9M1WNSt1a_8verifier5field1KEj2_E10initializeNCINvB1a_11get_or_initNCNvNtCsd8h9mZOP97a_3isa7program5g_pow0E0zE0E0B3w_" "FieldKClosure05" "FieldKClosure05"
