module

public import X86.Pilot.NC13SpecY
public import X86.Pilot.NC13BodyK
public import X86.Pilot.NC13BodyG2
public import X86.Pilot.NC13BodyF2
public import X86.Pilot.NC13BodyF3
public import X86.Pilot.NC13BodyA3
public import X86.Pilot.NC13BodyZ

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the task body and the contract

Every step of the task body (`NC13BodyInv.Steps`) from the callees' contracts, one turn of the task loop
(`TaskOkY`), and the contract over `PreY` (`spec`).
-/

namespace X86.Pilot.NC13BodyAll

open X86.Sym X86.Pilot.NC13Model X86.Pilot.NC13Steps2 X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit

@[expose] public section

section
variable [XHostV]

/-- **The task body's steps**, from the callees' contracts. -/
theorem steps {k : Nat} (hp : Placed X86.Code.F.New_call_48a0ed0b.code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hkn : Spec (Labels.label knownL) GkrKnown.Pre GkrKnown.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post)
    (hadd : Spec (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Post) : Steps k :=
  ⟨NC13BodyK.s58 hp, NC13BodyK.s109 hp hms, NC13BodyG.s133 hp hkn, NC13BodyG.s153 hp, NC13BodyF.s195 hp hmul,
    NC13BodyF.s217 hp hred, NC13BodyF.s220 hp hln, NC13BodyA.s246 hp hadd, NC13BodyN.s250 hp, NC13BodyG.s262 hp hkn,
    NC13BodyA3.s270 hp hln, NC13BodyA.s286 hp hadd, NC13BodyN.s291 hp, NC13BodyN.s164 hp, NC13BodyZ.s300 hp⟩

/-- **The contract**: placed anywhere, under `PreY`, the task stores each block's messages at its output and leaves
each group's values as the Rust does, given its callees' contracts. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.New_call_48a0ed0b.code k)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hkn : Spec (Labels.label knownL) GkrKnown.Pre GkrKnown.Post)
    (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post)
    (hadd : Spec (Labels.label addL) GkrMsgModel.Pre GkrMsgModel.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) NC13SpecY.PreY Post :=
  NC13SpecY.spec hp (taskOkY_of (steps hp hms hkn hmul hred hln hadd)) hbl hmc

end

end

end X86.Pilot.NC13BodyAll
