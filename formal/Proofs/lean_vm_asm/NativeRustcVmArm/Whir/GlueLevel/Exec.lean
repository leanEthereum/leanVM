module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.GlueLevel
public meta import Bridge.NativeRustcVmArm.Code.Vm.GlueLevel
public meta import NativeRustcVmArm.Whir.Common

namespace NativeRustcVmArm.Whir.GlueLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GlueLevel

@[expose] public section

/-- The prologue's frame and the initialized part of the WHIR state. -/
def entryS : SState := init [(112, true), (760, false)] (.ptr 0 112) [(.X0, .ptr 1 0)]

/-- The address computed by `madd`, 760 bytes short of the new slot. -/
def slotBaseS : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X21) (.lit 2576)) (.ptr 1 0)

/-- Frame, state header, next slot's header, and the input scalar λ. -/
def headerS : SState :=
  init [(112, true), (760, false), (32, false), (24, false)] (.ptr 0 0)
    [(.X0, .ptr 1 0), (.X1, .ptr 3 0)] [] [] [(slotBaseS, 2, -760)]

/-- The frame for the remaining arithmetic calls and epilogue. -/
def frameS : SState := init [(112, true)] (.ptr 0 0)

/-- The result block reads the frame and replaces only the running claim. -/
def resultS : SState := init [(112, true), (24, false)] (.ptr 0 0) [(.X25, .ptr 1 0)]

end

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 headerS
sym_block run_b2 := exec b2 frameS
sym_block run_b3 := exec b3 frameS
sym_block run_b4 := exec b4 resultS
sym_block run_b5 := exec b5 frameS

end NativeRustcVmArm.Whir.GlueLevel
