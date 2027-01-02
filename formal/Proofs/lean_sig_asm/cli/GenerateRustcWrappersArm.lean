module

public meta import Bridge.RustcIngest.Arm
public meta import RustcIngest.Generate

public meta def main (args : List String) : IO UInt32 :=
  Ingest.writeWrappers arm "Arm" "ingest_arm" "rustc/asm/sphincs-aarch64.s" "sphincs" none args
    (zeroAlignsFile := some "rustc/asm/sphincs-aarch64.aligns")
