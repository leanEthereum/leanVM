module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `parallel::drain_into_slots::<((), primitives_x86v3clmul::field::gf2_64x3::F192Unreduced), parallel::map_reduce_with_state<(), primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, parallel::fold_reduce<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#0}, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#1}, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#2}>::{closure#0}, &<keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#0}, parallel::fold_reduce<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#0}, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#1}, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#2}>::{closure#1}, <keccak_gkr_x86v3clmul::open::AtInstance>::value::{closure#2}>::{closure#0}>::{closure#1}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvMs_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4openNtB31_10AtInstance5value0NCB2W_s_0NCB2W_s0_0E0RB2U_NCB2y_s_0B4h_E0Es_0B33_" "OpenAtInstanceClosure1" "OpenAtInstanceClosure1"
