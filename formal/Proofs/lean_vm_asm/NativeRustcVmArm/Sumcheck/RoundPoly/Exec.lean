module

public import Elf.Arm.Sym
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSumcheckRoundPoly
public meta import Bridge.NativeRustcVmArm.Code.Vm.TStateSumcheckRoundPoly

/-!
# `sumcheck_round_poly`'s blocks, run by the symbolic executor

The frame is 144 bytes. Region 1 is the equality tag at entry, and the message
in the body. `claimS` also names the read-only claim in region 2 for the two
blocks that load its three limbs.
-/

namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateSumcheckRoundPoly

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- At the entry: the frame and the option tag at X3. -/
def entryS : SState := init [(144, true), (8, false)] (.ptr 0 144) [(.X3, .ptr 1 0)]

/-- In the frame: SP at its base and message at X19. -/
def bodyS : SState := init [(144, true), (120, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

/-- The frame, message and claim at X20. -/
def claimS : SState :=
  init [(144, true), (120, false), (24, false)] (.ptr 0 0)
    [(.X19, .ptr 1 0), (.X20, .ptr 2 0)]

/-- Only the frame is needed on failure. -/
def exitS : SState := init [(144, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 claimS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 bodyS
sym_block run_b6 := exec b6 (after b0 entryS)
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 (after b7 bodyS)
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 claimS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 exitS

end NativeRustcVmArm.Sumcheck.RoundPoly
