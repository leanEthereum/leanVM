module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<(&mut [core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>], &[usize], &[usize]), 1, parallel::chunks_mut<(&mut [core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>], &[usize], &[usize]), pcs_x86v3clmul::ntt::openings::built_rows<<pcs_x86v3clmul::ntt::twiddles::AdditiveNttF64>::finished_rows<<pcs_x86v3clmul::ntt::twiddles::AdditiveNttF64>::rows::{closure#2}>::{closure#0}>::{closure#1}::{closure#2}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Ntt.OpeningsBuiltRowsShim2.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Ntt" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutTQSINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64ERSjB35_EKj1_NCINvB9_10chunks_mutB18_NCNCINvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openings10built_rowsNCINvMB3M_NtNtB3O_8twiddles14AdditiveNttF6413finished_rowsNCNvB4O_4rowss0_0E0Es_0s0_0E0E0E0INtNtNtB1i_3ops8function6FnOnceTjjEE9call_once6vtableB3Q_" "OpeningsBuiltRowsShim2" "OpeningsBuiltRowsShim2"
