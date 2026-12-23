module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<(lean_vm_core_x86v3clmul::cpu::execute::Run, lean_vm_core_x86v3clmul::cpu::segments::Segment, alloc::vec::Vec<[u64; 25]>), 1, parallel::chunks_mut<(lean_vm_core_x86v3clmul::cpu::execute::Run, lean_vm_core_x86v3clmul::cpu::segments::Segment, alloc::vec::Vec<[u64; 25]>), parallel::for_each_mut<(lean_vm_core_x86v3clmul::cpu::execute::Run, lean_vm_core_x86v3clmul::cpu::segments::Segment, alloc::vec::Vec<[u64; 25]>), lean_vm_core_x86v3clmul::cpu::segments::finish::{closure#0}>::{closure#0}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Execute.ExecuteRunShim2.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Execute" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1d_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEKj1_NCINvB9_10chunks_mutB18_NCINvB9_12for_each_mutB18_NCNvB2a_6finish0E0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1f_" "ExecuteRunShim2" "ExecuteRunShim2"
