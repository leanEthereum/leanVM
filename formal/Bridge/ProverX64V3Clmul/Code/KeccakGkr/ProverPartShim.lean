module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<((alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 1600]>, alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 192]>), alloc::vec::Vec<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced>), parallel::map_reduce_with_state<(alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 1600]>, alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 192]>), alloc::vec::Vec<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced>, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#0}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#1}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#2}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#3}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.ProverPartShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4Partj640_EIBR_AB1o_jc0_EEIBR_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedEENCINvB9_21map_reduce_with_stateBP_B2A_NCNvMs0_B1q_NtB1q_5Layer21pack_products_buckets0NCB4v_s_0NCB4v_s0_0NCB4v_s1_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1s_" "ProverPartShim" "ProverPartShim"
