module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<((), (primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, primitives_x86v3clmul::field::gf2_64x3::F192Unreduced)), parallel::map_reduce_with_state<(), (primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, primitives_x86v3clmul::field::gf2_64x3::F192Unreduced), keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#0}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#1}, parallel::map_reduce_chunks_mut<core::mem::maybe_uninit::MaybeUninit<[primitives_x86v3clmul::field::gf2_64x3::F192; 4]>, 1, (), (primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, primitives_x86v3clmul::field::gf2_64x3::F192Unreduced), keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#0}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#1}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#2}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#3}>::{closure#0}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#3}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedBR_EENCINvB9_21map_reduce_with_stateuBQ_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13rows_and_sumsNCINvB2L_13step_sumcheckNCNvB2L_4opens_0E0E0NCB2I_s_0NCINvB9_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitANtBT_4F192j4_EKj1_uBQ_B2G_B4q_NCB2I_s0_0NCB2I_s1_0E0B6E_E0Es_0INtNtNtB5b_3ops8function6FnOnceTjjEE9call_once6vtableB2N_" "OpenRowsAndSumsShim" "OpenRowsAndSumsShim"
