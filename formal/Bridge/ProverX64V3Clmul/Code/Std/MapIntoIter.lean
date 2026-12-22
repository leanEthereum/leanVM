module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<std::collections::hash::map::IntoIter<u32, alloc::vec::Vec<u32>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.MapIntoIter.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtCs8ZKwes1zzDd_3std11collections4hash3map8IntoItermINtNtCsgFX3jaOk65H_5alloc3vec3VecmEEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul" "MapIntoIter" "StdMapIntoIter"
