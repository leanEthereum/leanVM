module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `parallel::for_each::<parallel::for_each_chunks_mut<(&mut [core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>], &[usize], &[usize]), 1, parallel::chunks_mut<(&mut [core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>], &[usize], &[usize]), pcs_x86v3clmul::ntt::openings::built_rows<<pcs_x86v3clmul::ntt::twiddles::AdditiveNttF64>::finished_rows<<pcs_x86v3clmul::ntt::twiddles::AdditiveNttF64>::rows::{closure#2}>::{closure#0}>::{closure#1}::{closure#2}>::{closure#0}>::{closure#0}>::{closure#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Ntt.OpeningsBuiltRowsClosure02.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Ntt" "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutTQSINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64ERSjB30_EKj1_NCINvB4_10chunks_mutB13_NCNCINvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openings10built_rowsNCINvMB3H_NtNtB3J_8twiddles14AdditiveNttF6413finished_rowsNCNvB4J_4rowss0_0E0Es_0s0_0E0E0E0B3L_" "OpeningsBuiltRowsClosure02" "OpeningsBuiltRowsClosure02"
