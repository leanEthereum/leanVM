module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<(((), alloc::vec::Vec<u64>), keccak_gkr_x86v3clmul::prover::Sums), parallel::map_reduce_with_state<((), alloc::vec::Vec<u64>), keccak_gkr_x86v3clmul::prover::Sums, <keccak_gkr_x86v3clmul::prover::Round>::pass<(), <keccak_gkr_x86v3clmul::prover::Round>::fold::{closure#3}, <keccak_gkr_x86v3clmul::prover::Round>::fold::{closure#2}>::{closure#0}, <keccak_gkr_x86v3clmul::prover::Sums as core::default::Default>::default, <keccak_gkr_x86v3clmul::prover::Round>::pass<(), <keccak_gkr_x86v3clmul::prover::Round>::fold::{closure#3}, <keccak_gkr_x86v3clmul::prover::Round>::fold::{closure#2}>::{closure#1}, <keccak_gkr_x86v3clmul::prover::Sums>::merge>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.ProverSumsShim2.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTTuINtNtCsgFX3jaOk65H_5alloc3vec3VecyEENtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4SumsENCINvB9_21map_reduce_with_stateBP_B1r_NCINvMs3_B1t_NtB1t_5Round4passuNCNvB30_4folds1_0NCB3s_s0_0E0NvYB1r_NtNtCskADBYZwJmSU_4core7default7Default7defaultNCB2X_s_0NvMs1_B1t_B1r_5mergeE0Es_0INtNtNtB44_3ops8function6FnOnceTjjEE9call_once6vtableB1v_" "ProverSumsShim2" "ProverSumsShim2"
