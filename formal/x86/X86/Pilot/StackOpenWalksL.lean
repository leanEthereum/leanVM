module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Sym
public import X86.Pilot.StackOpenWalksK
public meta import X86.Pilot.StackOpenWalksK

/-!
# `stack_open::open`: the patterns' loop's exit (442 to 479)

Cuts 353, 442, 460 (back from `from_elem`), 479, 537 (`.LStack_open_open_f2283302_67`, the empty-terms branch). `w442`: the next
claim (353) or `from_elem` of `A`; `w460`: the rows' loop's frame words.
-/

namespace X86.Pilot.StackOpenWalksL

open X86.Sym X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenWalksK

@[expose] public section

end

end X86.Pilot.StackOpenWalksL
