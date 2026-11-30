module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35All
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35FinAll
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
public import X86.Cfg.SpecWNC35RegEntry
public import X86.Cfg.SpecWNC35RegStore
public import X86.Cfg.SpecWNC35SpecR
public import X86.Cfg.SpecWNC35TurnBlk
public import X86.Cfg.SpecWNC35TurnBlkFold
public import X86.Cfg.SpecWNC35TurnBlkHead
public import X86.Cfg.SpecWNC35TurnBlkLanes
public import X86.Cfg.SpecWNC35TurnBlkMid
public import X86.Cfg.SpecWNC35TurnBlkMid2
public import X86.Cfg.SpecWNC35TurnBlkStack
public import X86.Cfg.SpecWNC35TurnLoop
public import X86.Cfg.SpecWNC35TurnMain
public import X86.Cfg.SpecWNC35TurnPat0
public import X86.Cfg.SpecWNC35TurnPfx1
public import X86.Cfg.SpecWNC35TurnPfx2
public import X86.Cfg.SpecWNC35TurnPfx4
public import X86.Cfg.SpecWNC35TurnRing0
public import X86.Cfg.SpecWNC35TurnTail
public import X86.Cfg.SpecWFieldDot
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWEndRun
public import X86.Cfg.SpecWFromElemF128
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWXmulXAt
public import X86.Cfg.SpecWXmulXAtF128

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35All`

`taskOkOf`, `spec` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35All

open X86.Sym X86.Alloc X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The body** (32 to 852), from the callees' contracts and the two turns. -/
theorem taskOkOfW {k : Nat} (hp : Placed code k)
    (hend : SpecWX Alloc.Reg (Labels.label NC35TurnPfx4.endL) EndRun.Pre EndRun.Wt EndRun.Post)
    (hfe : SpecWX Alloc.Reg (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FromElemF128.Wt FeLv)
    (hdot : SpecWX Alloc.Reg (Labels.label NC35FinS649b.dotL) FieldDot.Pre FieldDot.Wt FieldDot.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hred : SpecWX Alloc.Reg (Labels.label NC35FinRingWalks.redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    (hr8 : SpecWX Alloc.Reg (Labels.label NC35TurnBlkHead.r8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post)
    (hr16 : SpecWX Alloc.Reg (Labels.label NC35TurnBlkMid.r16L) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    (hxa : SpecWX Alloc.Reg (Labels.label NC35TurnBlkStack.xaL) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post)
    (hxa2 : SpecWX Alloc.Reg (Labels.label NC35TurnBlkFold.xa2L) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hfree : SpecWX Alloc.Reg (Labels.label "free") Alloc.FreePre Alloc.OldWin Alloc.FreePost)
    (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin RustAllocNN.PmOk)
    (hpt : PatTurnOkW k) (hrt : RingTurnOkW k) : TaskOkW k BP V35 :=
  NC35BodyPre9.taskOkW hp hfe hpm hms
    (NC35TurnMain.hTurnOkW hp hend hmc (NC35TurnBlk.blkOkW hp hr8 hr16 hxa hxa2 hmc hms) hpt hrt)
    (NC35FinAll.finishOkOfW hp hend hfe hdot hmc hms hred hfree)

/-- **The contract** with the registry (`DispatchAllocProject.PostR`), placed anywhere, from the callees' contracts
and the two turns. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hend : SpecWX Alloc.Reg (Labels.label NC35TurnPfx4.endL) EndRun.Pre EndRun.Wt EndRun.Post)
    (hfe : SpecWX Alloc.Reg (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FromElemF128.Wt FeLv)
    (hdot : SpecWX Alloc.Reg (Labels.label NC35FinS649b.dotL) FieldDot.Pre FieldDot.Wt FieldDot.Post)
    (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hred : SpecWX Alloc.Reg (Labels.label NC35FinRingWalks.redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    (hr8 : SpecWX Alloc.Reg (Labels.label NC35TurnBlkHead.r8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post)
    (hr16 : SpecWX Alloc.Reg (Labels.label NC35TurnBlkMid.r16L) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    (hxa : SpecWX Alloc.Reg (Labels.label NC35TurnBlkStack.xaL) XmulXAt.Pre XmulXAt.Wt XmulXAt.Post)
    (hxa2 : SpecWX Alloc.Reg (Labels.label NC35TurnBlkFold.xa2L) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hfree : SpecWX Alloc.Reg (Labels.label "free") Alloc.FreePre Alloc.OldWin Alloc.FreePost)
    (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin RustAllocNN.PmOk)
    (hpt : PatTurnOkW k) (hrt : RingTurnOkW k) :
    SpecWX Alloc.Reg (Host.addrOf k) (fun m => Pre m ∧ BP m) Wt (DispatchAllocProject.PostR V35) :=
  NC35SpecR.specRW hp (taskOkOfW hp hend hfe hdot hmc hms hred hr8 hr16 hxa hxa2 hfree hpm hpt hrt)

end

end X86.Pilot.NC35All

end
