module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<core::array::Guard<alloc::vec::Vec<core::ops::range::Range<usize>>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.ArrayGuard.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtB4_5array5GuardINtNtCsgFX3jaOk65H_5alloc3vec3VecINtNtNtB4_3ops5range5RangejEEEECsfRVUItdVKpH_23lean_vm_core_x86v3clmul" "ArrayGuard" "StdArrayGuard"
