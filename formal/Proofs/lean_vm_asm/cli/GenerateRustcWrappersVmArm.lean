module

public meta import Bridge.RustcIngest.Arm
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers { arm with ns := "NativeRustcVmArm" } "Arm" "ingest_arm_vm" "rustc_vm/vm/asm/vm-aarch64.s" #["leanvm"]
    (some "rustc_vm/ingest/vm-names.txt") args
