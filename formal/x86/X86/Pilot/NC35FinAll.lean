module

public import X86.Pilot.NC35FinTask
public import X86.Pilot.NC35FinS600
public import X86.Pilot.NC35FinS612
public import X86.Pilot.NC35FinS633
public import X86.Pilot.NC35FinS649a
public import X86.Pilot.NC35FinS702
public import X86.Pilot.NC35FinRing724
public import X86.Pilot.NC35FinRing740
public import X86.Pilot.NC35FinRing760
public import X86.Pilot.NC35FinRing775
public import X86.Pilot.NC35FinRing782
public import X86.Pilot.NC35FinRing809
public import X86.Pilot.NC35FinRing818
public import X86.Pilot.NC35FinS835

/-!
# `Terms::project`'s pool task (`New_call_35`): `finish`, all steps

`FinishOk` (600 to 852) from the callees' contracts: `NC35FinTask.finishOk` over the proved steps.
-/

namespace X86.Pilot.NC35FinAll

open X86.Sym X86.Alloc X86.Code.F.New_call_35 X86.Pilot.NC35Body

@[expose] public section

variable [AllocModel] [XHost]

/-- **`finish` and the frees** (600 to 852), from the callees' contracts: `end_run`, `from_elem`, `dot`, `memcpy`,
`memset`, `Acc8::reduce`, `free`. -/
theorem finishOkOf {k : Nat} (hp : Placed code k)
    (her : Spec (Labels.label NC35FinS600.erL) EndRun.Pre EndRun.Post)
    (hfe : Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FeLv)
    (hdot : Spec (Labels.label NC35FinS649b.dotL) FieldDot.Pre FieldDot.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hred : Spec (Labels.label NC35FinRingWalks.redL) AccReduce.Pre AccReduce.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : FinishOk k :=
  NC35FinTask.finishOk ⟨NC35FinS600.s600 hp her hfe, NC35FinS612.s612 hp, NC35FinS633.s633 hp,
    NC35FinS649a.s649 hp hdot, NC35FinS702.s702 hp, NC35FinRing724.s724 hp hmc, NC35FinRing740.s735 hp hmc hred,
    NC35FinRing760.s760 hp hms, NC35FinRing775.s775 hp hmc, NC35FinRing782.s782 hp hmc, NC35FinRing809.s809 hp,
    NC35FinRing818.s818 hp, NC35FinS835.s835 hp hfree⟩

end

end X86.Pilot.NC35FinAll
