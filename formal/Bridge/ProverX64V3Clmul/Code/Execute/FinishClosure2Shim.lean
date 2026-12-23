module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<u32, 1, parallel::chunks_mut<u32, lean_vm_core_x86v3clmul::cpu::segments::finish::{closure#2}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Execute.FinishClosure2Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Execute" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutmKj1_NCINvB9_10chunks_mutmNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments6finishs0_0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1G_" "FinishClosure2Shim" "FinishClosure2Shim"
