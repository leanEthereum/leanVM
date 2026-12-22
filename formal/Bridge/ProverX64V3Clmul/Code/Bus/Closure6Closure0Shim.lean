module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<(alloc::vec::Vec<primitives_x86v3clmul::field::f192x8::avx2::F64x8>, [primitives_x86v3clmul::field::f192x8::avx2::Prod8; 3]), parallel::map_reduce_with_state<alloc::vec::Vec<primitives_x86v3clmul::field::f192x8::avx2::F64x8>, [primitives_x86v3clmul::field::f192x8::avx2::Prod8; 3], lean_vm_core_x86v3clmul::table_sumcheck::expand::{closure#6}::{closure#0}, lean_vm_core_x86v3clmul::table_sumcheck::expand::{closure#6}::{closure#1}, parallel::map_reduce_chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::f192x8::avx2::F192x8>, 2, alloc::vec::Vec<primitives_x86v3clmul::field::f192x8::avx2::F64x8>, [primitives_x86v3clmul::field::f192x8::avx2::Prod8; 3], lean_vm_core_x86v3clmul::table_sumcheck::expand::{closure#6}::{closure#0}, lean_vm_core_x86v3clmul::table_sumcheck::expand::{closure#6}::{closure#1}, lean_vm_core_x86v3clmul::table_sumcheck::expand::{closure#6}::{closure#2}, lean_vm_core_x86v3clmul::table_sumcheck::xor<3>>::{closure#0}, lean_vm_core_x86v3clmul::table_sumcheck::xor<3>>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Bus.Closure6Closure0Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Bus" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x84avx25F64x8EANtB1o_5Prod8j3_ENCINvB9_21map_reduce_with_stateBP_B2u_NCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck6expands4_00NCB3p_s_0NCINvB9_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtB1o_6F192x8EKj2_BP_B2u_B3n_B4A_NCB3p_s0_0INvB3t_3xorKB2H_EE0B6Q_E0Es_0INtNtNtB5l_3ops8function6FnOnceTjjEE9call_once6vtableB3v_" "Closure6Closure0Shim" "Closure6Closure0Shim"
