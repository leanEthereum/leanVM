module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<alloc::boxed::Box<[alloc::boxed::Box<[core::sync::atomic::Atomic<usize>]>]>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.BoxedBox2.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSIBC_SINtNtNtB4_4sync6atomic6AtomicjEEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul" "BoxedBox2" "StdBoxedBox2"
