module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<alloc::vec::into_iter::IntoIter<(alloc::vec::Vec<(&str, usize)>, alloc::vec::Vec<u32>, bool)>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.IntoIterIntoIter.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterTINtBG_3VecTRejEEIB1r_mEbEEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul" "IntoIterIntoIter" "StdIntoIterIntoIter"
