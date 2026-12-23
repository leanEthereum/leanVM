module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `<alloc::raw_vec::RawVec<[[u8; 32]; 2]>>::grow_one`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Std.RawVecGrowOne.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Std" "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecAAhj20_j2_E8grow_oneCs7VU6Pm764Vb_21primitives_x86v3clmul" "RawVecGrowOne" "StdRawVecGrowOne"
