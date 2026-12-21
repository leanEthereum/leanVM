module

public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `transcript_new`

`ingest_arm_fn` elaborates `Transcript.New.code` from `transcript_new` in the committed assembly
`rustc/asm/transcript-aarch64.s`, which `rustc/build-transcript.sh` pins, with the
alignment file `Proofs/lean_prover_asm/ingest/aligns.sh` writes beside it.
-/

ingest_arm_fn "transcript" "NativeRustcProverArm" "Transcript" "transcript_new" "New"
