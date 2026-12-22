module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<core::iter::adapters::map::Map<core::iter::adapters::filter_map::FilterMap<alloc::vec::into_iter::IntoIter<parallel::Slot<((alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 1600]>, alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 192]>), alloc::vec::Vec<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced>)>>, parallel::map_reduce_with_state<(alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 1600]>, alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 192]>), alloc::vec::Vec<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced>, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#0}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#1}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#2}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#3}>::{closure#1}>, parallel::map_reduce_with_state<(alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 1600]>, alloc::vec::Vec<[keccak_gkr_x86v3clmul::prover::Part; 192]>), alloc::vec::Vec<primitives_x86v3clmul::field::gf2_64x3::F192Unreduced>, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#0}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#1}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#2}, <keccak_gkr_x86v3clmul::prover::Layer>::pack_products_buckets::{closure#3}>::{closure#2}>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.ProverPartMap.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters3map3MapINtNtBG_10filter_map9FilterMapINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterINtCsbEINLP2WzYj_8parallel4SlotTTINtB1I_3VecANtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4Partj640_EIB2Z_AB3a_jc0_EEIB2Z_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192UnreducedEEEENCINvB2u_21map_reduce_with_stateB2X_B4n_NCNvMs0_B3c_NtB3c_5Layer21pack_products_buckets0NCB6n_s_0NCB6n_s0_0NCB6n_s1_0Es_0ENCB5J_s0_0EEB3e_" "ProverPartMap" "ProverPartMap"
