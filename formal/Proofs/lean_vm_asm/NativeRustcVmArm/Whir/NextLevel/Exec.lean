module

public import NativeRustcVmArm.Transcript.FrameRun
public import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Transcript.FrameRun

/-! Symbolic states for the next-level prologue, transcript prefix and shared exit. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.NextLevel NativeRustcVmArm.Transcript

@[expose] public section

/-- The prologue's save slots, above the 192 bytes of locals. -/
def slots : Slots := [(192, .X29), (200, .X30), (208, .X26), (216, .X25), (224, .X24),
  (232, .X23), (240, .X22), (248, .X21), (256, .X20), (264, .X19)]

/-- X27 and X28 are untouched and need no save slot. -/
def keptRegs : List XReg := [.X27, .X28]

abbrev entryS : SState := init [(272, true)] (.ptr 0 272)
abbrev fS : SState := init [(272, true)] (.ptr 0 0)

/-- The first stacked argument can alias the workspace, so read it separately. -/
abbrev argS : SState := init [(8, true)] (.ptr 0 (-272))
abbrev stateS : SState := init [(35344, false)] .sp [(.X20, .ptr 0 0)]

/-- The computed address of the fresh slot. -/
def gSym : Sym := .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 2576))
  (.reg .X20)) (.lit 760)

abbrev pointS : SState := init [(272, true), (2576, false)] (.ptr 0 0)
  [(.X26, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 fS
sym_block run_b2a := exec (b2.take 1) argS
sym_block run_b2b := exec (b2.drop 1) stateS
sym_block run_b3 := exec b3 fS
sym_block run_b4a := exec (b4.take 6) fS
sym_block run_b4b := exec (b4.drop 6) pointS
sym_block run_b5 := exec b5 fS
sym_block run_b6 := exec b6 fS
sym_block run_b7 := exec b7 fS
sym_block run_b8 := exec b8 fS
sym_block run_b9 := exec b9 fS
sym_block run_b10 := exec b10 fS
sym_block run_b20 := exec b20 fS
sym_block run_b21 := exec b21 fS

end NativeRustcVmArm.Whir.NextLevel
