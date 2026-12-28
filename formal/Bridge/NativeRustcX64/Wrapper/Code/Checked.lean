module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: the wrapper `sphincs_verify_checked`

`ingest_x64_fn` elaborates `Wrapper.Checked.code` from `sphincs_verify_checked` in the committed assembly
`rustc/asm/wrapper-x86_64.s`, which `rustc/build.sh` pins. `faithful.sh` checks the printed code
against that assembly.
-/

ingest_x64_fn "wrapper" "NativeRustcX64" "Wrapper" "sphincs_verify_checked" "Checked"
