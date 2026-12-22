module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `parallel::for_each::<parallel::for_each_chunks_mut<primitives_x86v3clmul::field::gf2_64::F64, 1, parallel::chunks_mut<primitives_x86v3clmul::field::gf2_64::F64, <pcs_x86v3clmul::ntt::deep::DeepPass>::in_place::{closure#0}>::{closure#0}>::{closure#0}>::{closure#0}`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Ntt" "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt4deepNtB2y_8DeepPass8in_place0E0E0E0B2C_" "DeepDeepPassClosure0" "DeepDeepPassClosure0"
