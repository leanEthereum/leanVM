module

public meta import Bridge.RustcIngest.X64
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers x64 "X64" "ingest_x64" "rustc/asm/signatures-x86_64.s" #["xmss", "sphincs"] none args
    (zeroAlignsFile := some "rustc/asm/signatures-x86_64.aligns")
