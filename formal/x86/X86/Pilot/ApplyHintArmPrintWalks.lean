module

public import X86.Pilot.ApplyHintWalks
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 15 (`Print`): its walk

`cell_at(fp, cell)?`: from the arm's label (directive 312) the walk reads the hint's `cell` (region 1, the hint's
first 8 bytes) and either returns `Ok(())` through the pops (`.L_11`) or, past `MAX_CELLS`, reaches the
`Fault::OutOfMemory` tail (`.L_6`, 695, a cut).
-/

namespace X86.Pilot.ApplyHint.Print

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48

@[expose] public section

/-- At the arm: the frame (region 0, RSP 8 into it) and the hint (region 1, R13). -/
def SP : SState := init [216, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

sym_walk wP := run code jumps [695] 312 SP

theorem wP_ok0 : (wP.S0.reg .rsp == some (.ptr 0 8) && writesWithin wP.S0 [] && wP.S0.regions == [216, 8]) = true := by
  decide +kernel

theorem wP_ok1 : (wP.S1.reg .rsp == some (.ptr 0 216) && popsOk wP.S1 0 pushes && wP.S1.reg .rax == some (.lit 0) &&
    writesWithin wP.S1 [] && wP.S1.regions == [216, 8]) = true := by decide +kernel

end

end X86.Pilot.ApplyHint.Print
