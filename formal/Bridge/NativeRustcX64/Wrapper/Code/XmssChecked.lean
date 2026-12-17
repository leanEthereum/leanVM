module

public import Kraken.X64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.X64

/-!
# Ingested rustc code: the wrapper `xmss_verify_checked`

`ingest_x64_fn` elaborates `Wrapper.XmssChecked.code` from `xmss_verify_checked` in the committed assembly
`rustc/asm/xmss-wrapper-x86_64.s`, which `rustc/build.sh` pins. `faithful.sh` checks the printed code
against that assembly.
-/

ingest_x64_fn "xmss-wrapper" "NativeRustcX64" "Wrapper" "xmss_verify_checked" "XmssChecked"
