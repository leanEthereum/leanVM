module

public meta import Bridge.RustcIngest.Arm
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers arm "Arm" "ingest_arm" "rustc/asm/signatures-aarch64.s" #["xmss", "sphincs"] none args
    (zeroAlignsFile := some "rustc/asm/signatures-aarch64.aligns")
