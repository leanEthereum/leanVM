module

public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `transcript_sample`

`ingest_arm_fn` elaborates `Transcript.Sample.code` from `transcript_sample` in the committed assembly
`rustc/asm/transcript-aarch64.s`, which `rustc/build-transcript.sh` pins, with the
alignment file `Proofs/lean_prover_asm/ingest/aligns.sh` writes beside it.
-/

ingest_arm_fn "transcript" "NativeRustcProverArm" "Transcript" "transcript_sample" "Sample"
