module

public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: `transcript_observe`

`ingest_arm_fn` elaborates `Transcript.Observe.code` from `transcript_observe` in the committed assembly
`rustc/asm/transcript-aarch64.s`, which `rustc/build-transcript.sh` pins, with the
alignment file `Proofs/lean_prover_asm/ingest/aligns.sh` writes beside it.
-/

ingest_arm_fn "transcript" "NativeRustcProverArm" "Transcript" "transcript_observe" "Observe"
