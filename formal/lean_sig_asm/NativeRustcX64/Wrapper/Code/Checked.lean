module

public import Kraken.X64.Syntax
public import NativeRustcArm.Code.Infix
public meta import RustcIngest.X64

ingest_x64_fn "wrapper" "NativeRustcX64" "Wrapper" "sphincs_verify_checked" "Checked"
