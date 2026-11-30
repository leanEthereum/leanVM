module

public import X86.Pilot.ApplyHintArmPrint
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym
public meta import X86.Pilot.ApplyHintArmPrintWalks
public meta import X86.Pilot.ApplyHintOomWalks

/-!
# `cpu::execute::apply_hint`, arm 0 (`FrameAddress`): its walks

`g.note(cell_at(fp, offset)?)`: from the arm's label (directive 14) the walk reads the hint's `offset` (region 1) and
either reaches the `Fault::OutOfMemory` tail (`.L_6`, 695, a cut) or calls `GPow::note` on `fp + offset`; from its
return (22) a walk to `Ok(())` through the pops.
-/

namespace X86.Pilot.ApplyHint.Frame

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48

@[expose] public section

sym_walk wA := run code jumps [695] 14 Print.SP
sym_walk wB := run code jumps [] 22 SF

theorem wA_ok0 : (wA.S0.reg .rsp == some (.ptr 0 8) && writesWithin wA.S0 [] && wA.S0.regions == [216, 8]) = true := by
  decide +kernel

theorem wA_ok1 : (wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .rdi == some (.reg .rcx) &&
    wA.S1.reg .rsi == some Print.cS && writesWithin wA.S1 [(0, 0, 8)] && wA.S1.regions == [216, 8]) = true := by
  decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 0 216) && popsOk wB.S0 0 pushes && wB.S0.reg .rax == some (.lit 0) &&
    writesWithin wB.S0 [] && wB.S0.regions == [216]) = true := by decide +kernel

end

end X86.Pilot.ApplyHint.Frame
