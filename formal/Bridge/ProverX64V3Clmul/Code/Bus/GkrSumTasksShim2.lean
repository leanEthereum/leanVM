module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<[primitives_x86v3clmul::field::gf2_64x3::F192; 4], parallel::map_reduce<[primitives_x86v3clmul::field::gf2_64x3::F192; 4], lean_vm_core_x86v3clmul::gkr::sum_tasks<<lean_vm_core_x86v3clmul::gkr::QuaternaryLayerState>::fold_and_message_scalar::{closure#0}>::{closure#0}, <lean_vm_core_x86v3clmul::gkr::QuaternaryLayerState>::fold_and_message_scalar::{closure#0}, lean_vm_core_x86v3clmul::gkr::add4>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Bus.GkrSumTasksShim2.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Bus" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_NCINvB9_10map_reduceBO_NCINvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr9sum_tasksNCNvMs0_B2l_NtB2l_20QuaternaryLayerState23fold_and_message_scalar0E0B3e_NvB2l_4add4E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2n_" "GkrSumTasksShim2" "GkrSumTasksShim2"
