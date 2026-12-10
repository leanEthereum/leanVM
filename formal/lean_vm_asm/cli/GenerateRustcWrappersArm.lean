module

public meta import RustcIngest.Arm
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers { arm with ns := "NativeRustcVmArm" } "Arm" "ingest_arm_vm" "rustc/vm/asm/vm-aarch64.s" #["leanvm"]
    (some "rustc/ingest/vm-names.txt") args
