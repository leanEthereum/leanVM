module

public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1.Names
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1.Part0
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1.Part1
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenRowsAndSumsClosure1.Part2
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `parallel::drain_into_slots::<((), (primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, primitives_x86v3clmul::field::gf2_64x3::F192Unreduced)), parallel::map_reduce_with_state<(), (primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, primitives_x86v3clmul::field::gf2_64x3::F192Unreduced), keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#0}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#1}, parallel::map_reduce_chunks_mut<core::mem::maybe_uninit::MaybeUninit<[primitives_x86v3clmul::field::gf2_64x3::F192; 4]>, 1, (), (primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, primitives_x86v3clmul::field::gf2_64x3::F192Unreduced), keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#0}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#1}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#2}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#3}>::{closure#0}, keccak_gkr_x86v3clmul::open::rows_and_sums<keccak_gkr_x86v3clmul::open::step_sumcheck<keccak_gkr_x86v3clmul::open::open::{closure#1}>::{closure#0}>::{closure#3}>::{closure#0}>::{closure#1}`, from its 3 parts

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedBM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open13rows_and_sumsNCINvB2G_13step_sumcheckNCNvB2G_4opens_0E0E0NCB2D_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitANtBO_4F192j4_EKj1_uBL_B2B_B4l_NCB2D_s0_0NCB2D_s1_0E0B6z_E0Es_0B2I_" "OpenRowsAndSumsClosure1" "OpenRowsAndSumsClosure1" "OpenRowsAndSumsClosure1"
