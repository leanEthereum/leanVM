module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<primitives_x86v3clmul::field::gf2_64::F64, 1, parallel::chunks_mut<primitives_x86v3clmul::field::gf2_64::F64, <pcs_x86v3clmul::ntt::twiddles::AdditiveNttF64>::hand_over::{closure#0}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Ntt" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB9_10chunks_mutB18_NCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB2H_8twiddles14AdditiveNttF649hand_over0E0E0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableB2J_" "TwiddlesAdditiveNttF64Shim" "TwiddlesAdditiveNttF64Shim"
