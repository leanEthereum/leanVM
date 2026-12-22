module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<std::sync::once::Once>::call_once_force::<<std::sync::once_lock::OnceLock<alloc::boxed::Box<[core::sync::atomic::Atomic<bool>]>>>::initialize<<std::sync::once_lock::OnceLock<alloc::boxed::Box<[core::sync::atomic::Atomic<bool>]>>>::get_or_init<<pcs_x86v3clmul::merkle::Progress>::claim::{closure#0}>::{closure#0}, !>::{closure#0}>::{closure#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Commit.MerkleProgressClosure02.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Commit" "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1b_8OnceLockINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSINtNtNtCskADBYZwJmSU_4core4sync6atomic6AtomicbEEE10initializeNCINvB1a_11get_or_initNCNvMs0_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB3J_8Progress5claim0E0zE0E0B3L_" "MerkleProgressClosure02" "MerkleProgressClosure02"
