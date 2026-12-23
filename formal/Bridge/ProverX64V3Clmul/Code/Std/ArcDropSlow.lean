module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<alloc::sync::Arc<std::thread::lifecycle::Packet<()>>>::drop_slow`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.ArcDropSlow.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcINtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle6PacketuEE9drop_slowCsbEINLP2WzYj_8parallel" "ArcDropSlow" "StdArcDropSlow"
