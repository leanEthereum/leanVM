module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<&std::fs::File as alloc::io::read::Read>::read_to_string`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Runtime.FileReadToString.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Runtime" "_RNvXs7_NtCs8ZKwes1zzDd_3std2fsRNtB5_4FileNtNtNtCsgFX3jaOk65H_5alloc2io4read4Read14read_to_string" "FileReadToString" "FileReadToString"
