module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `core::ptr::drop_glue::<alloc::vec::Vec<parallel::Slot<((alloc::vec::Vec<u64>, alloc::vec::Vec<u64>), keccak_gkr_x86v3clmul::prover::Sums)>>>`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.KeccakGkr.ProverSumsVec.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "KeccakGkr" "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecINtCsbEINLP2WzYj_8parallel4SlotTTIBC_yEB1F_ENtNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4SumsEEEEB1U_" "ProverSumsVec" "ProverSumsVec"
