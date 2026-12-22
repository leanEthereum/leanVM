module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<(alloc::boxed::Box<keccak_gkr_x86v3clmul::skip_clmul::SkipBlock>, alloc::vec::Vec<[u64; 7]>), parallel::map_reduce_with_state<alloc::boxed::Box<keccak_gkr_x86v3clmul::skip_clmul::SkipBlock>, alloc::vec::Vec<[u64; 7]>, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#1}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#2}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#3}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#4}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul10skip_clmul9SkipBlockEINtNtBU_3vec3VecAyj7_EENCINvB9_21map_reduce_with_stateBP_B2q_NCNvMs0_NtB1s_6proverNtB3x_5Layer9skip_sumss_0NCB3r_s0_0NCB3r_s1_0NCB3r_s2_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB1s_" "SkipClmulSkipBlockShim" "SkipClmulSkipBlockShim"
