module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: `transcript_sample`

`ingest_x64_fn` elaborates `Transcript.Sample.code` from `transcript_sample` in the committed assembly
`rustc/asm/transcript-x86_64.s`, which `rustc/build-transcript.sh` pins, with the
alignment file `Proofs/lean_prover_asm/ingest/aligns.sh` writes beside it.
-/

ingest_x64_fn "transcript" "NativeRustcProverX64" "Transcript" "transcript_sample" "Sample"
