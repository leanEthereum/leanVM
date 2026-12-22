module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<[primitives_x86v3clmul::field::gf2_64x3::F192; 1], 1, parallel::chunks_mut<[primitives_x86v3clmul::field::gf2_64x3::F192; 1], keccak_gkr_x86v3clmul::open::step_sums<1>::{closure#2}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.OpenStepSumsShim3.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutANtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192j1_KB2a_NCINvB9_10chunks_mutB18_NCINvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4open9step_sumsKB2a_Es0_0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2N_" "OpenStepSumsShim3" "OpenStepSumsShim3"
