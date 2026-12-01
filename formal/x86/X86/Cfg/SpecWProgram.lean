module

public import X86.Cfg.SpecWGPowers
public import X86.Cfg.SpecWGPow
public import X86.Cfg.SpecWClmulLow
public import X86.Code.Placed

/-!
# Validation in the program: `g_powers`' pool task, every step's writes confined, no hypothesis

The confined contracts of `clmul_low`, `g_pow` and `g_powers`' task at their addresses in the program, each callee's
discharged as `Program.lean` discharges the plain ones. `gPowersTaskW` holds with no hypothesis but the program.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- `verifier::field::clmul_low`, confined to its pushes' slots. -/
theorem clmulLowW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Field_clmul_low_9a83680f.offset) ClmulLow.Pre (fun m => InRange (ClmulLow.F m) 48)
      ClmulLow.Post :=
  ClmulLow.specW (X86.Code.F.Field_clmul_low_9a83680f.placed h)

/-- `isa::program::g_pow`, confined to its stack below the return address. -/
theorem gPowW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Program_g_pow_e150fc98.offset) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post :=
  GPow.specW (X86.Code.F.Program_g_pow_e150fc98.placed h)
    (SpecW.at_entry (X86.Code.F.Field_clmul_low_9a83680f.placed h) X86.Code.F.Field_clmul_low_9a83680f.entry_at (clmulLowW h))

/-- **The pool task of `stable_primitives::field::g_powers`**, confined to its range's slots and its stack below the
return address. -/
theorem gPowersTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_390ccfe5.offset) GPowersTask.Pre GPowersTask.Wt GPowersTask.Post :=
  GPowersTask.specW (X86.Code.F.New_call_390ccfe5.placed h)
    (SpecW.at_entry (X86.Code.F.Program_g_pow_e150fc98.placed h) X86.Code.F.Program_g_pow_e150fc98.entry_at (gPowW h))

/-- The same as the concurrency layer's contract, no external function. -/
theorem gPowersTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_390ccfe5.offset) GPowersTask.Pre GPowersTask.Wt
      GPowersTask.Post :=
  (gPowersTaskW h).specG

end

end X86.Pilot.ProgramW
