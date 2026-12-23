module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<[[primitives_x86v3clmul::field::gf2_64x3::F192; 4]; 3], parallel::map_reduce<[[primitives_x86v3clmul::field::gf2_64x3::F192; 4]; 3], lean_vm_core_x86v3clmul::gkr::vertical::fold::{closure#6}, lean_vm_core_x86v3clmul::gkr::vertical::fold::{closure#4}, lean_vm_core_x86v3clmul::gkr::vertical::fold::{closure#5}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Bus.FoldClosure6Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Bus" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsAANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j4_j3_NCINvB9_10map_reduceBO_NCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkr8vertical4folds4_0NCB2m_s2_0NCB2m_s3_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2s_" "FoldClosure6Shim" "FoldClosure6Shim"
