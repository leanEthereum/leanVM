module

public import NativeRustcArm.Code.Sphincs.Names

/-!
# The leanSPHINCS program's `.rodata` tables and dead labels

Written by `rustc/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check` fails
when this file is stale.
-/

namespace NativeRustcArm

/-- The Keccak round constants, identified by `Sphincs.rc_data`. -/
@[expose] public def roundConstantsLabel : String := Sphincs.Symbols.rodata0Label

/-- The layer heights, identified by `Sphincs.lh_data`. -/
@[expose] public def layerHeightsLabel : String := Sphincs.Symbols.rodata7Label

/-- The labels the proved code refers to outside its functions and the two tables above: the panic
entries it calls, and the data that only its panic paths (blocks ending in a call to a panic
entry) refer to. A linked ELF may place them anywhere. -/
@[expose] public def deadLabels : List String :=
  [ Sphincs.Symbols.trap0Label,
    Sphincs.Symbols.trap1Label,
    Sphincs.Symbols.rodata2Label,
    Sphincs.Symbols.rodata3Label,
    Sphincs.Symbols.rodata4Label,
    Sphincs.Symbols.rodata5Label,
    Sphincs.Symbols.rodata8Label ]

end NativeRustcArm
