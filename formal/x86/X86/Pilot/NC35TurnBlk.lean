module

public import X86.Pilot.NC35TurnBlkLanes
public import X86.Pilot.NC35TurnBlkMid2
public import X86.Pilot.NC35TurnBlkFold

/-!
# `Terms::project`'s pool task (`New_call_35`): `sequences.block`

`BlkOk` (134 to 234): the head (`NC35TurnBlkHead`), then by the tag `Lanes` (`NC35TurnBlkLanes`), `StackXf`
(`NC35TurnBlkMid`, `NC35TurnBlkStack`) or `FoldedXf` (`NC35TurnBlkMid2`, `NC35TurnBlkFold`), given the callees'
contracts: `whir_lanes::row` and `xmul::x_at` over `F64` and `F128`, `memcpy`, `memset`.
-/

namespace X86.Pilot.NC35TurnBlk

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35TurnDefs
open X86.Pilot.NC35TurnBlkHead X86.Pilot.NC35TurnBlkLanes X86.Pilot.NC35TurnBlkMid X86.Pilot.NC35TurnBlkMid2
open X86.Pilot.NC35TurnBlkStack X86.Pilot.NC35TurnBlkFold

@[expose] public section

variable [AllocModel] [XHost]

/-- **`sequences.block`** (134 to 234), from the callees' contracts. -/
theorem blkOk {k : Nat} (hp : Placed code k) (hr8 : Spec (Labels.label r8L) WhirRow8.Pre WhirRow8.Post)
    (hr16 : Spec (Labels.label r16L) WhirRow.Pre WhirRow.Post)
    (hxa : Spec (Labels.label xaL) XmulXAt.Pre XmulXAt.Post)
    (hxa2 : Spec (Labels.label xa2L) XmulXAtF128.Pre XmulXAtF128.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) : BlkOk k :=
  fun _ hpre hP _ _ _ _ st hA => Eventually.bind (head hp hr8 hpre hP st hA) fun st1 h1 =>
    h1.elim (fun h1 => lanes hp hms hmc hpre hP st1 h1) fun h1 =>
      Eventually.bind (from150 hp hr8 hpre hP st1 h1) fun st2 h2 =>
        h2.elim (fun h2 => loop165 hp hxa hpre hP st2 h2) fun h2 =>
          Eventually.bind (from197 hp hr16 hpre hP st2 h2) fun st3 h3 => loop212 hp hxa2 hpre hP st3 h3

end

end X86.Pilot.NC35TurnBlk
