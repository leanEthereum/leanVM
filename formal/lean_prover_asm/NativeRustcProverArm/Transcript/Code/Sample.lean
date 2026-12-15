module

public import Kraken.AArch64.Syntax
public import Elf.Infix
public meta import RustcIngest.Arm

/-!
# Ingested rustc code: `transcript_sample`

`ingest_arm_fn` elaborates `Transcript.Sample.code` from `transcript_sample` in the committed assembly
`rustc/asm/transcript-aarch64.s`, which `rustc/build.sh` pins, with the
alignment file `rustc/ingest/aligns.sh` writes beside it.
-/

ingest_arm_fn "transcript" "NativeRustcProverArm" "Transcript" "transcript_sample" "Sample"
