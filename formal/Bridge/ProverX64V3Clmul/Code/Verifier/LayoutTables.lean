module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `verifier::layout::tables`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Verifier.LayoutTables.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

set_option maxRecDepth 4096 in
ingest_x64_prover "Verifier" "_RNvNtCs2L9M1WNSt1a_8verifier6layout6tables" "LayoutTables"
