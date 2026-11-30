module

public import X86.Pilot.NC35FinAll
public import X86.Pilot.NC35BodyPre9
public import X86.Pilot.NC35TurnMain
public import X86.Pilot.NC35TurnBlk
public import X86.Pilot.NC35Spec
public import X86.Pilot.NC35SpecR

/-!
# `Terms::project`'s pool task (`New_call_35`): the contract from the callees'

The body (`TaskOk`) from the prelude (`NC35BodyPre9.taskOk`), the `h` loop's turn (`NC35TurnMain.hTurnOk` with the
block, `NC35TurnBlk.blkOk`) and `finish` (`NC35FinAll.finishOkOf`); then the contract (`NC35Spec.spec`) and its form
with the registry (`NC35SpecR.specR`). Open: a pattern's turn (`PatTurnOk`) and a ring's turn (`RingTurnOk`).
-/

namespace X86.Pilot.NC35All

open X86.Sym X86.Alloc X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs

@[expose] public section

variable [AllocModel] [XHost]

/-- **The body** (32 to 852), from the callees' contracts and the two turns. -/
theorem taskOkOf {k : Nat} (hp : Placed code k)
    (hend : Spec (Labels.label NC35TurnPfx4.endL) EndRun.Pre EndRun.Post)
    (hfe : Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FeLv)
    (hdot : Spec (Labels.label NC35FinS649b.dotL) FieldDot.Pre FieldDot.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hred : Spec (Labels.label NC35FinRingWalks.redL) AccReduce.Pre AccReduce.Post)
    (hr8 : Spec (Labels.label NC35TurnBlkHead.r8L) WhirRow8.Pre WhirRow8.Post)
    (hr16 : Spec (Labels.label NC35TurnBlkMid.r16L) WhirRow.Pre WhirRow.Post)
    (hxa : Spec (Labels.label NC35TurnBlkStack.xaL) XmulXAt.Pre XmulXAt.Post)
    (hxa2 : Spec (Labels.label NC35TurnBlkFold.xa2L) XmulXAtF128.Pre XmulXAtF128.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk)
    (hpt : PatTurnOk k) (hrt : RingTurnOk k) : TaskOk k BP V35 :=
  NC35BodyPre9.taskOk hp hfe hpm hms
    (NC35TurnMain.hTurnOk hp hend hmc (NC35TurnBlk.blkOk hp hr8 hr16 hxa hxa2 hmc hms) hpt hrt)
    (NC35FinAll.finishOkOf hp hend hfe hdot hmc hms hred hfree)

/-- **The contract** with the registry (`DispatchAllocProject.PostR`), placed anywhere, from the callees' contracts
and the two turns. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hend : Spec (Labels.label NC35TurnPfx4.endL) EndRun.Pre EndRun.Post)
    (hfe : Spec (Labels.label NC35BodyWalks.feL) FromElemF128.Pre FeLv)
    (hdot : Spec (Labels.label NC35FinS649b.dotL) FieldDot.Pre FieldDot.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hred : Spec (Labels.label NC35FinRingWalks.redL) AccReduce.Pre AccReduce.Post)
    (hr8 : Spec (Labels.label NC35TurnBlkHead.r8L) WhirRow8.Pre WhirRow8.Post)
    (hr16 : Spec (Labels.label NC35TurnBlkMid.r16L) WhirRow.Pre WhirRow.Post)
    (hxa : Spec (Labels.label NC35TurnBlkStack.xaL) XmulXAt.Pre XmulXAt.Post)
    (hxa2 : Spec (Labels.label NC35TurnBlkFold.xa2L) XmulXAtF128.Pre XmulXAtF128.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpm : Spec (Labels.label "posix_memalign") PosixMemalignPre RustAllocNN.PmOk)
    (hpt : PatTurnOk k) (hrt : RingTurnOk k) :
    Spec (Host.addrOf k) (fun m => Pre m ∧ BP m) (DispatchAllocProject.PostR V35) :=
  NC35SpecR.specR hp (taskOkOf hp hend hfe hdot hmc hms hred hr8 hr16 hxa hxa2 hfree hpm hpt hrt)

end

end X86.Pilot.NC35All
