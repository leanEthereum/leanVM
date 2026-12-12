module

public meta import RustcIngest.X64
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers { x64 with ns := "NativeRustcVmX64" } "X64" "ingest_x64_vm" "rustc/vm/asm/vm-x86_64.s" #["leanvm"]
    (some "rustc/ingest/vm-names.txt") args (some vmEmptyAligns)
