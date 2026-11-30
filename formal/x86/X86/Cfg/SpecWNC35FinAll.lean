module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinAll
public import X86.Cfg.SpecWNC35FinRing724
public import X86.Cfg.SpecWNC35FinRing735
public import X86.Cfg.SpecWNC35FinRing740
public import X86.Cfg.SpecWNC35FinRing760
public import X86.Cfg.SpecWNC35FinRing775
public import X86.Cfg.SpecWNC35FinRing782
public import X86.Cfg.SpecWNC35FinRing809
public import X86.Cfg.SpecWNC35FinRing818
public import X86.Cfg.SpecWNC35FinS600
public import X86.Cfg.SpecWNC35FinS612
public import X86.Cfg.SpecWNC35FinS633
public import X86.Cfg.SpecWNC35FinS649a
public import X86.Cfg.SpecWNC35FinS649b
public import X86.Cfg.SpecWNC35FinS649c
public import X86.Cfg.SpecWNC35FinS702
public import X86.Cfg.SpecWNC35FinS835
public import X86.Cfg.SpecWNC35FinTask
public import X86.Cfg.SpecWFieldDot
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWEndRun
public import X86.Cfg.SpecWFromElemF128

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinAll`

`finishOkOf` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinAll

open X86.Sym X86.Alloc X86.Code.F.New_call_35 X86.Pilot.NC35Body
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`finish` and the frees** (600 to 852), from the callees' contracts: `end_run`, `from_elem`, `dot`, `memcpy`,
`memset`, `Acc8::reduce`, `free`. -/
theorem finishOkOfW {k : Nat} (hp : Placed code k)
    (her : SpecWX Alloc.Reg (Labels.label NC35FinS600.erL) EndRun.Pre EndRun.Wt EndRun.Post)
    (hfe : SpecWX Alloc.Reg (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FromElemF128.Wt FeLv)
    (hdot : SpecWX Alloc.Reg (Labels.label NC35FinS649b.dotL) FieldDot.Pre FieldDot.Wt FieldDot.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hred : SpecWX Alloc.Reg (Labels.label NC35FinRingWalks.redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    (hfree : SpecWX Alloc.Reg (Labels.label "free") Alloc.FreePre Alloc.OldWin Alloc.FreePost) : FinishOkW k :=
  NC35FinTask.finishOkW ⟨NC35FinS600.s600W hp her hfe, NC35FinS612.s612W hp, NC35FinS633.s633W hp,
    NC35FinS649a.s649W hp hdot, NC35FinS702.s702W hp, NC35FinRing724.s724W hp hmc, NC35FinRing740.s735W hp hmc hred,
    NC35FinRing760.s760W hp hms, NC35FinRing775.s775W hp hmc, NC35FinRing782.s782W hp hmc, NC35FinRing809.s809W hp,
    NC35FinRing818.s818W hp, NC35FinS835.s835W hp hfree⟩

end

end X86.Pilot.NC35FinAll

end
