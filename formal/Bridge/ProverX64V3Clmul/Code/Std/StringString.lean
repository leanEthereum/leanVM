module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `std::fs::write::<&alloc::string::String, alloc::string::String>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.StringString.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RINvNtCs8ZKwes1zzDd_3std2fs5writeRNtNtCsgFX3jaOk65H_5alloc6string6StringBw_ECsfRVUItdVKpH_23lean_vm_core_x86v3clmul" "StringString" "StdStringString"
