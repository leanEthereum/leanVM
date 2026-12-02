module

public import Kraken.AArch64.Syntax
public import NativeRustcArm.Code.Infix
public meta import RustcIngest.Arm

ingest_arm_fn "wrapper" "NativeRustcArm" "Wrapper" "sphincs_verify_checked" "Checked"
