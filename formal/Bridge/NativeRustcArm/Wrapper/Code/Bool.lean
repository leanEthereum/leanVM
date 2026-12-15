module

public import Kraken.AArch64.Syntax
public import Bridge.Elf.Infix
public meta import Bridge.RustcIngest.Arm

/-!
# Ingested rustc code: the wrapper `sphincs_verify_bool`

`ingest_arm_fn` elaborates `Wrapper.Bool.code` from `sphincs_verify_bool` in the committed assembly
`rustc/asm/wrapper-aarch64.s`, which `rustc/build.sh` pins. `faithful.sh` checks the printed code
against that assembly.
-/

ingest_arm_fn "wrapper" "NativeRustcArm" "Wrapper" "sphincs_verify_bool" "Bool"
