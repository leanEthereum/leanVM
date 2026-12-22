module

public import Bridge.NativeRustcVmArm.Code.Vm.Names

/-!
# The leanVM program's `.rodata` tables and dead labels

Written by `Proofs/lean_vm_asm/ingest/wrappers.sh` from committed rustc assembly. `wrappers.sh --check`
fails when this file is stale.
-/

namespace NativeRustcVmArm

/-- The labels of the tables the proved code reads outside its panic paths, in the assembly's order. -/
@[expose] public def tableLabels : List String :=
  [ Vm.Symbols.rodata0Label,
    Vm.Symbols.rodata1Label,
    Vm.Symbols.rodata2Label,
    Vm.Symbols.rodata3Label,
    Vm.Symbols.rodata4Label,
    Vm.Symbols.rodata5Label,
    Vm.Symbols.rodata6Label,
    Vm.Symbols.rodata7Label,
    Vm.Symbols.rodata8Label,
    Vm.Symbols.rodata9Label,
    Vm.Symbols.rodata10Label,
    Vm.Symbols.rodata11Label,
    Vm.Symbols.rodata12Label,
    Vm.Symbols.rodata13Label,
    Vm.Symbols.rodata14Label,
    Vm.Symbols.rodata15Label,
    Vm.Symbols.rodata16Label,
    Vm.Symbols.rodata17Label,
    Vm.Symbols.rodata18Label,
    Vm.Symbols.rodata19Label,
    Vm.Symbols.rodata20Label,
    Vm.Symbols.rodata21Label ]

/-- The labels the proved code refers to outside its functions and the tables above: the panic
entries it calls, and the data that only its panic paths (blocks ending in a call to a panic
entry) refer to. A linked ELF may place them anywhere. -/
@[expose] public def deadLabels : List String :=
  [  ]

end NativeRustcVmArm
