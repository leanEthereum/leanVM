module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<core::iter::adapters::map::Map<core::iter::adapters::filter_map::FilterMap<alloc::vec::into_iter::IntoIter<parallel::Slot<(alloc::boxed::Box<keccak_gkr_x86v3clmul::skip_clmul::SkipBlock>, alloc::vec::Vec<[u64; 7]>)>>, parallel::map_reduce_with_state<alloc::boxed::Box<keccak_gkr_x86v3clmul::skip_clmul::SkipBlock>, alloc::vec::Vec<[u64; 7]>, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#1}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#2}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#3}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#4}>::{closure#1}>, parallel::map_reduce_with_state<alloc::boxed::Box<keccak_gkr_x86v3clmul::skip_clmul::SkipBlock>, alloc::vec::Vec<[u64; 7]>, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#1}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#2}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#3}, <keccak_gkr_x86v3clmul::prover::Layer>::skip_sums::{closure#4}>::{closure#2}>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockMap.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters3map3MapINtNtBG_10filter_map9FilterMapINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterINtCsbEINLP2WzYj_8parallel4SlotTINtNtB1K_5boxed3BoxNtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul10skip_clmul9SkipBlockEINtB1I_3VecAyj7_EEEENCINvB2u_21map_reduce_with_stateB2X_B4i_NCNvMs0_NtB3k_6proverNtB5o_5Layer9skip_sumss_0NCB5i_s0_0NCB5i_s1_0NCB5i_s2_0Es_0ENCB4E_s0_0EEB3k_" "SkipClmulSkipBlockMap" "SkipClmulSkipBlockMap"
