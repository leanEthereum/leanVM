module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<core::result::Result<(), core::io::error::Error>>::expect`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.ResultExpect.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RNvMNtCskADBYZwJmSU_4core6resultINtB2_6ResultuNtNtNtB4_2io5error5ErrorE6expectCsfRVUItdVKpH_23lean_vm_core_x86v3clmul" "ResultExpect" "StdResultExpect"
