module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<parallel::for_each<parallel::for_each_chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>, 1, parallel::chunks_mut<core::mem::maybe_uninit::MaybeUninit<primitives_x86v3clmul::field::gf2_64x3::F192>, <lean_vm_core_x86v3clmul::gkr::QuaternaryLayerState>::fold_scalar::{closure#3}>::{closure#0}>::{closure#0}>::{closure#0} as core::ops::function::FnOnce<(usize, usize)>>::call_once::{shim:vtable#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateShim.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Bus" "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB9_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB9_10chunks_mutB18_NCNvMs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3gkrNtB3F_20QuaternaryLayerState11fold_scalars1_0E0E0E0INtNtNtB1f_3ops8function6FnOnceTjjEE9call_once6vtableB3H_" "GkrQuaternaryLayerStateShim" "GkrQuaternaryLayerStateShim"
