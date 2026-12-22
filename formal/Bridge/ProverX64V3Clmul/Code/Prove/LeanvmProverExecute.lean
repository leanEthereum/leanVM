<<<<<<< HEAD
module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `leanvm_prover_execute`

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Prove.LeanvmProverExecute.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Prove" "leanvm_prover_execute" "LeanvmProverExecute"
||||||| f89d1d98e5
=======
module

public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute.Names
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute.Part0
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute.Part1
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `leanvm_prover_execute`, from its 2 parts

Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates `ProverX64V3Clmul.Prove.LeanvmProverExecute.code` from the
assembly `rustc_prover/build.sh` writes. `wrappers.sh --check` fails when this file is stale.
-/

ingest_x64_prover "Prove" "leanvm_prover_execute" "LeanvmProverExecute" "LeanvmProverExecute"
>>>>>>> prover-fv/a-codesplit
