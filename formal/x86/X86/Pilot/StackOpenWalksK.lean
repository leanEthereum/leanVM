module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Sym

/-!
# `stack_open::open`: the patterns' loop's walks (353 to 479)

Cuts 353, 362, 369, 373, 380, 385, 400, 407, 415, 419, 427, 438, 442, 479. `w353c`/`w353o`: claim `c`'s slot at RBP
(region 1) and its `StackClaim` (region 2, or for the OOD claim frame 1056, aliased in region 0). `w385`: element `e`
of pattern `j` (region 2 at `R15 + RCX - 8`) against frame `1264 + 16 e` (region 1 at `RSP + RCX + 1232`), region 0
the 64 bytes around the return slot.
-/

namespace X86.Pilot.StackOpenWalksK

open X86.Sym X86.Code.F.Stack_open_open_f2283302

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SF : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4
def S353c : SState := (((init [5456, 8, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
  (.load 1 0 8) 2 0
def S353o : SState := (((init [5456, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbp) 1 0).withAlias
  (.load 1 0 8) 0 1088
def S385 : SState := (((init [64, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.ptr 0 32) (.reg .rcx)) 1 (-1232)).withAlias (.bin .add .W64 (.reg .r15) (.reg .rcx)) 2 8

end

end X86.Pilot.StackOpenWalksK
