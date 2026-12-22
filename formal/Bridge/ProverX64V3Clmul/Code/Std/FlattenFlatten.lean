module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<core::iter::adapters::flatten::Flatten<core::iter::adapters::rev::Rev<alloc::vec::into_iter::IntoIter<alloc::vec::Vec<u8>>>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.FlattenFlatten.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtNtB4_4iter8adapters7flatten7FlattenINtNtBG_3rev3RevINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterINtB1C_3VechEEEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul" "FlattenFlatten" "StdFlattenFlatten"
