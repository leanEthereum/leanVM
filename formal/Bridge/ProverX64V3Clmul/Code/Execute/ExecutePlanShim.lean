module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::map_collect<(alloc::vec::Vec<(&str, usize)>, alloc::vec::Vec<u32>, bool), <lean_vm_core_x86v3clmul::cpu::execute::Plan>::new::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Execute.ExecutePlanShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Execute" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_11map_collectTINtNtCsgFX3jaOk65H_5alloc3vec3VecTRejEEIB12_mEbENCNvMs7_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB1V_4Plan3new0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1Z_" "ExecutePlanShim" "ExecutePlanShim"
