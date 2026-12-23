module

public meta import Bridge.RustcIngest.X64
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers { x64 with ns := "NativeRustcVmX64" } "X64" "ingest_x64_vm" "rustc_vm/vm/asm/vm-x86_64.s" #["leanvm"]
    (some "rustc_vm/ingest/vm-names.txt") args (zeroAlignsFile := some vmZeroAligns)
