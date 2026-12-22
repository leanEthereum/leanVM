module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<((), alloc::vec::Vec<[primitives_x86v3clmul::field::gf2_64x3::F192Unreduced; 64]>), parallel::map_reduce_with_state<(), alloc::vec::Vec<[primitives_x86v3clmul::field::gf2_64x3::F192Unreduced; 64]>, parallel::fold_reduce<alloc::vec::Vec<[primitives_x86v3clmul::field::gf2_64x3::F192Unreduced; 64]>, keccak_gkr_x86v3clmul::open::slot_slices::{closure#0}, keccak_gkr_x86v3clmul::open::slot_slices::{closure#1}, keccak_gkr_x86v3clmul::open::slot_slices::{closure#2}>::{closure#0}, &keccak_gkr_x86v3clmul::open::slot_slices::{closure#0}, parallel::fold_reduce<alloc::vec::Vec<[primitives_x86v3clmul::field::gf2_64x3::F192Unreduced; 64]>, keccak_gkr_x86v3clmul::open::slot_slices::{closure#0}, keccak_gkr_x86v3clmul::open::slot_slices::{closure#1}, keccak_gkr_x86v3clmul::open::slot_slices::{closure#2}>::{closure#1}, keccak_gkr_x86v3clmul::open::slot_slices::{closure#2}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuINtNtCsgFX3jaOk65H_5alloc3vec3VecANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x313F192Unreducedj40_EENCINvB9_21map_reduce_with_stateuBQ_NCINvB9_11fold_reduceBQ_NCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open11slot_slices0NCB3E_s_0NCB3E_s0_0E0RB3C_NCB3g_s_0B4L_E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB3I_" "SlotSlicesClosure0Shim" "SlotSlicesClosure0Shim"
