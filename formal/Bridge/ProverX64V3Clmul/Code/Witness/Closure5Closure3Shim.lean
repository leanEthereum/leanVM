module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>, 1, parallel::chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>, parallel::for_each_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>, parallel::fill<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64::F64>, lean_vm_core_x86v3clmul::cpu::layout::build::{closure#5}::{closure#3}>::{closure#0}>::{closure#0}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Witness.Closure5Closure3Shim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Witness" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EKj1_NCINvB9_10chunks_mutB18_NCINvB9_12for_each_mutB18_NCINvB9_4fillB18_NCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s1_0E0E0E0E0E0INtNtNtB1f_3ops8function6FnOnceTjjEE9call_once6vtableB4l_" "Closure5Closure3Shim" "Closure5Closure3Shim"
