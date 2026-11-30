module

public import X86.Pilot.NodeAggCuts

/-!
# `Node::__aggregate_with`: the plans' cuts

`PlanOk` (383 to `Mid`) split at 398, where the first `Region::plan` (the leanXMSS region) returned: its result at 384
(`RegFresh`: the region's four vectors, their blocks new since the entry), the frame words at 72 and 160 (the
leanSPHINCS claims' length and capacity), `M362`. `Plan1Ok` is 383 to 398, `Plan2Ok` the rest, split at 474 (both
regions in the cover array at 704, `M474`): `Plan2aOk` and `Plan2bOk`.
-/

namespace X86.Pilot.NodeAggCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The memory at 398**: `M362`, the leanSPHINCS claims, their length and capacity at 72 and 160. -/
structure MP (m : MachineData) (d : DataMem) (P : BitVec 64) : Prop where
  mem : M362 m d P
  raw : RawAt m d (ptrAt d (fa m 928)) (ptrAt m.dmem (rsH m)) 7804 (nRs m)
  w72 : word d (fa m 72) = BitVec.ofNat 64 (nRs m)
  w160 : word d (fa m 160) = BitVec.ofNat 64 (nRs m)

variable (F : Fns)

/-- **At 398** (the leanXMSS region planned): the count in RBX, `da_pick` in R12, the result's slot in R14, the lists'
block in R15; the leanXMSS claims' block in RBP; `MP`; the region at 384. -/
structure L398 (m : MachineData) (d : MachineData) : Prop where
  rbx : d.regs.get64 .rbx = reg m .rcx
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r14 : d.regs.get64 .r14 = fa m 384
  r15 : d.regs.get64 .r15 = word d.dmem (fa m 312)
  mem : MP m d.dmem (d.regs.get64 .rbp)
  rx : RegFresh m d.dmem (fa m 384) (rgX F m)

/-- The leanXMSS region planned. -/
def IPlan1 (m : MachineData) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L398 F m d

variable (k K Kc D : Nat)

/-- **The leanXMSS region** (383 to 398): `Region::plan` of the raw leanXMSS claims and the children's lists. -/
def Plan1Ok : Prop := Step F k K Kc D fun m => ∀ st, At k K m 383 (ISDone m) st →
  Eventually stepX (At k K m 398 (IPlan1 F m)) st

/-- **The rest of the plans** (398 to `Mid`): the leanSPHINCS region, the checks, the vectors. -/
def Plan2Ok : Prop := Step F k K Kc D fun m => ∀ st, At k K m 398 (IPlan1 F m) st → Eventually stepX (Mid F k K m) st

/-- **The memory at 474** (both regions planned): `MP` with the leanXMSS claims' block `P` at 560, the leanXMSS region
at 704 and the leanSPHINCS one at 800 (the cover array), their addresses less 48 at 648 and 656. -/
structure M474 (m : MachineData) (d : DataMem) : Prop where
  mp : MP m d (word d (fa m 560))
  rx : RegFresh m d (fa m 704) (rgX F m)
  rs : RegFresh m d (fa m 800) (rgS F m)
  w648 : word d (fa m 648) = fa m 752
  w656 : word d (fa m 656) = fa m 848

/-- **At 474**: `da_pick` in R12, the lists' block in R15; `M474`. -/
structure L474 (m : MachineData) (d : MachineData) : Prop where
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r15 : d.regs.get64 .r15 = word d.dmem (fa m 312)
  mem : M474 F m d.dmem

/-- Both regions planned. -/
def IPlan2 (m : MachineData) (d : MachineData) : Prop :=
  (∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) ∧ L474 F m d

/-- **The leanSPHINCS region** (398 to 474): the second `Region::plan`, the cover array, the coverage's check. -/
def Plan2aOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 398 (IPlan1 F m) st →
  Eventually stepX (At k K m 474 (IPlan2 F m)) st

/-- **The vectors** (474 to `Mid`). -/
def Plan2bOk : Prop := Step F k K Kc D fun m => ∀ st, At k K m 474 (IPlan2 F m) st → Eventually stepX (Mid F k K m) st

variable {F k K Kc D}

theorem plan2Ok_of (h1 : Plan2aOk F k K Kc D) (h2 : Plan2bOk F k K Kc D) : Plan2Ok F k K Kc D :=
  fun hp hc m hpre st h => Eventually.bind (h1 hp hc m hpre st h) fun _ h => h2 hp hc m hpre _ h

theorem planOk_of (h1 : Plan1Ok F k K Kc D) (h2 : Plan2Ok F k K Kc D) : PlanOk F k K Kc D :=
  fun hp hc m hpre st h => Eventually.bind (h1 hp hc m hpre st h) fun _ h => h2 hp hc m hpre _ h

end

end

end X86.Pilot.NodeAggCuts
