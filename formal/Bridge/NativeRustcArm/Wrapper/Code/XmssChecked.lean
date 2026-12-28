module

public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: the wrapper `xmss_verify_checked`

`ingest_arm_fn` elaborates `Wrapper.XmssChecked.code` from `xmss_verify_checked` in the committed assembly
`rustc/asm/xmss-wrapper-aarch64.s`, which `rustc/build.sh` pins. `faithful.sh` checks the printed code
against that assembly.
-/

ingest_arm_fn "xmss-wrapper" "NativeRustcArm" "Wrapper" "xmss_verify_checked" "XmssChecked"
