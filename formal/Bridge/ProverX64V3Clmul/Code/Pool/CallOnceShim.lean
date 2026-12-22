module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::drain_into_slots<primitives_x86v3clmul::field::gf2_64x3::F192, parallel::map_reduce<primitives_x86v3clmul::field::gf2_64x3::F192, primitives_x86v3clmul::multilinear::mle_eval_par::{closure#1}, primitives_x86v3clmul::multilinear::mle_eval_par::{closure#0}, primitives_x86v3clmul::multilinear::mle_eval_par::{closure#2}>::{closure#0}>::{closure#1} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Pool.CallOnceShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Pool" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192NCINvB9_10map_reduceBO_NCNvNtBU_11multilinear12mle_eval_pars_0NCB2e_0NCB2e_s0_0E0Es_0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBU_" "CallOnceShim" "PoolCallOnceShim"
