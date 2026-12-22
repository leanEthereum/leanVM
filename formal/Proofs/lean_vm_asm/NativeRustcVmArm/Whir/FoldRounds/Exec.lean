module

public import NativeRustcVmArm.Whir.Common
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRounds
public meta import Bridge.NativeRustcVmArm.Code.Vm.FoldRounds
public meta import NativeRustcVmArm.Whir.Common

/-!
# Plain folding: tested blocks

The first two blocks check and resize the alpha buffer. The 96-byte frame holds the sumcheck's
result and the copied claim. On success the final block writes the claim back to the WHIR state.
-/

namespace NativeRustcVmArm.Whir.FoldRounds

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRounds

@[expose] public section

/-- The function takes its frame after checking and writing the state's new alpha count. -/
def entryS : SState := init [(96, true), (13640, false)] (.ptr 0 96) [(.X2, .ptr 1 0)]

/-- The prologue's two saved registers. -/
def slots : List (Nat × XReg) := [(80, .X30), (88, .X19)]

/-- After the call, the WHIR workspace pointer saved in X19 and the frame are live. -/
def resultS : SState := init [(96, true), (13640, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b3 := exec b3 (after b1 (after b0 entryS))
sym_block run_b4 := exec b4 resultS
sym_block run_b5 := exec b5 (after b4 resultS)
sym_block run_b6 := exec b6 (after b4 resultS)

end NativeRustcVmArm.Whir.FoldRounds
