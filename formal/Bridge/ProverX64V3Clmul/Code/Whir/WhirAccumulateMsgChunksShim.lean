module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<((), (primitives_x86v3clmul::field::f192x8::sum::Acc8, primitives_x86v3clmul::field::f192x8::sum::Acc8)), parallel::map_reduce_with_state<(), (primitives_x86v3clmul::field::f192x8::sum::Acc8, primitives_x86v3clmul::field::f192x8::sum::Acc8), pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#0}, pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#1}, parallel::map_reduce_chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>, 2, (), (primitives_x86v3clmul::field::f192x8::sum::Acc8, primitives_x86v3clmul::field::f192x8::sum::Acc8), pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#0}, pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#1}, pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#2}, pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#3}>::{closure#0}, pcs_x86v3clmul::whir::accumulate_msg_chunks<pcs_x86v3clmul::whir::fold_and_msg_lsb::{closure#0}>::{closure#3}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Whir.WhirAccumulateMsgChunksShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Whir" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x83sum4Acc8BR_EENCINvB9_21map_reduce_with_stateuBQ_NCINvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir21accumulate_msg_chunksNCNvB2F_16fold_and_msg_lsb0E0NCB2C_s_0NCINvB9_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtBX_8gf2_64x34F192EKj2_uBQ_B2A_B46_NCB2C_s0_0NCB2C_s1_0E0B6r_E0Es_0INtNtNtB4R_3ops8function6FnOnceTjjEE9call_once6vtableB2H_" "WhirAccumulateMsgChunksShim" "WhirAccumulateMsgChunksShim"
