module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<((), [primitives_x86v3clmul::field::f192x8::avx2::Prod8; 2]), parallel::map_reduce_with_state<(), [primitives_x86v3clmul::field::f192x8::avx2::Prod8; 2], lean_vm_core_x86v3clmul::table_sumcheck::fold_and_message::{closure#0}, lean_vm_core_x86v3clmul::table_sumcheck::fold_and_message::{closure#1}, parallel::map_reduce_chunks_mut<primitives_x86v3clmul::field::f192x8::avx2::F192x8, 4, (), [primitives_x86v3clmul::field::f192x8::avx2::Prod8; 2], lean_vm_core_x86v3clmul::table_sumcheck::fold_and_message::{closure#0}, lean_vm_core_x86v3clmul::table_sumcheck::fold_and_message::{closure#1}, lean_vm_core_x86v3clmul::table_sumcheck::fold_and_message::{closure#2}, lean_vm_core_x86v3clmul::table_sumcheck::xor<2>>::{closure#0}, lean_vm_core_x86v3clmul::table_sumcheck::xor<2>>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Bus.FoldAndMessageClosure0Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Bus" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuANtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x84avx25Prod8j2_ENCINvB9_21map_reduce_with_stateuBQ_NCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck16fold_and_message0NCB2D_s_0NCINvB9_21map_reduce_chunks_mutNtBT_6F192x8Kj4_uBQ_B2B_B3T_NCB2D_s0_0INvB2F_3xorKB1Y_EE0B59_E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2H_" "FoldAndMessageClosure0Shim" "FoldAndMessageClosure0Shim"
