module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `parallel::drain_into_slots::<((), [primitives_x86v3clmul::field::gf2_64x3::F192; 64]), parallel::map_reduce_with_state<(), [primitives_x86v3clmul::field::gf2_64x3::F192; 64], parallel::fold_reduce<[primitives_x86v3clmul::field::gf2_64x3::F192; 64], pcs_x86v3clmul::ring_switch::fold_1b_rows::{closure#0}, pcs_x86v3clmul::ring_switch::fold_1b_rows::{closure#1}, pcs_x86v3clmul::ring_switch::xor_accs>::{closure#0}, &pcs_x86v3clmul::ring_switch::fold_1b_rows::{closure#0}, parallel::fold_reduce<[primitives_x86v3clmul::field::gf2_64x3::F192; 64], pcs_x86v3clmul::ring_switch::fold_1b_rows::{closure#0}, pcs_x86v3clmul::ring_switch::fold_1b_rows::{closure#1}, pcs_x86v3clmul::ring_switch::xor_accs>::{closure#1}, pcs_x86v3clmul::ring_switch::xor_accs>::{closure#0}>::{closure#1}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Whir.Fold1bRowsClosure0Closure1.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Whir" "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j40_ENCINvB4_21map_reduce_with_stateuBL_NCINvB4_11fold_reduceBL_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul11ring_switch12fold_1b_rows0NCB2R_s_0NvB2T_8xor_accsE0RB2P_NCB2t_s_0B40_E0Es_0B2V_" "Fold1bRowsClosure0Closure1" "Fold1bRowsClosure0Closure1"
