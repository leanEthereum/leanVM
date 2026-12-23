module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<std::sync::once_lock::OnceLock<alloc::boxed::Box<[core::sync::atomic::Atomic<bool>]>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.OnceLockOnceLock.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCs8ZKwes1zzDd_3std4sync9once_lock8OnceLockINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSINtNtNtB4_4sync6atomic6AtomicbEEEECs1Q7I9Pn6ABD_14pcs_x86v3clmul" "OnceLockOnceLock" "StdOnceLockOnceLock"
