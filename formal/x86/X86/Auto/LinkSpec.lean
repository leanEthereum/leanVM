module

public import X86.Auto.LinkS0p
public import X86.Auto.ViewFn
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof: the return and the contract
Turn 1 done, the walk returns; both turns chained from the entry to the return (`spec`, `Mem::link`'s contract
`Link.Pre`/`Link.Post`, whose callees' contracts are hypotheses).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

omit [XHostV] in
/-- The return address over the erased entry: the `Mem`'s blocks miss its slot. -/
theorem retOf_E0 (hpre : Pre m) : X86.retOf (E0 m) = X86.retOf m := by
  have hM := hpre.1.memAt
  obtain ⟨e0, e1, hsp, hn⟩ := frame hpre
  have hq : ∀ i < 8, InRange (rspOf m - BitVec.ofNat 64 96) 104 (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    have n1 : NoWrap (rspOf m - BitVec.ofNat 64 96) 104 := by
      unfold NoWrap
      omega_only [e0, hn, hsp, lStk_eq]
    rw [X86.Sym.inRange_iff n1, e0, X86.Sym.toNat_add_ofNat _ _ (by omega_only [hn, hi])]
    omega_only [hsp, hn, lStk_eq, hi]
  unfold X86.retOf
  change Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (E0 m).dmem (rspOf m) 8).getD 0)) = _
  rw [loadInt_congr (fun i hi => eraseM_out (fun h => hM.notMemQ (frameWin hpre (hq i hi)) h))]

/-- **Turn 1 done**: the return. -/
theorem stepDb1 (hp : Placed code k) (hpre : Pre m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k (E0 m) 96 (OA m ++ J) cDb1 (IDb 1 m) g st) :
    Eventually (stepX) (fun st' =>
      st'.pc = X86.retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  have he := id hA.p
  have hmo : mF m 1 = (mwOf m).link (aOf m) (bOf m) :=
    (link1_eq ((mwOf m).link1 (aOf m) (bOf m)) (bOf m) (aOf m)).symm
  refine hA.walk hp wDb1 (by walk_ret) ⟨?_, trivial⟩
  · refine leafRetW hA (ws := [1]) (by decide +kernel) fun st' hm hc h1 h2 h3 h4 => ?_
    have hd := dmem_of hm hA.wf (by decide +kernel)
    refine ⟨?_, h2, ?_, h3.1, h3.2.2⟩
    · rw [h1]
      exact retOf_E0 hpre
    · show MemEff m.dmem st'.data.dmem _ _ _
      rw [hd, ← hmo]
      exact he

end

end X86.Auto.Link
