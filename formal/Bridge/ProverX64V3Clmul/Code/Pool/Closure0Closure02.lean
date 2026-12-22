module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `parallel::for_each::<parallel::for_each_chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>, 1, parallel::chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>, primitives_x86v3clmul::multilinear::fill_eq_table::{closure#1}>::{closure#0}>::{closure#0}>::{closure#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Pool.Closure0Closure02.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Pool" "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNvNtB24_11multilinear13fill_eq_tables_0E0E0E0B24_" "Closure0Closure02" "PoolClosure0Closure02"
