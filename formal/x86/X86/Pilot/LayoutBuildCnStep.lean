module

public import X86.Pilot.LayoutBuildCnMain

/-!
# `cpu::layout::build`: the bytecode counters' dispatch (`CountsOk`)

`wC0` from `At708` to `dispatch(len, New_call_11, &closure)` (the closure at frame 264, the captures at 432), what
the dispatch entry knows (`CnD`), `dispatch`'s contract over `cnF`, and on the join column 3 written: `At127`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.LayoutBuildCnWalks
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Window 3's slots as an interval of addresses. -/
theorem cnOut_iff {D : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {d : MachineData}
    (h : Pre D TP m) (hb : BodyF D V m B d) {s e : Nat} (hse : s < e) (he : e ≤ wl m 3)
    {p : BitVec 64} :
    cnOut m B s e p ↔ (wptr m B 3).toNat + 8 * s ≤ p.toNat ∧ p.toNat < (wptr m B 3).toNat + 8 * e := by
  have qs := h.ck.qSz
  have hw3 := win_in_q h (c := 3) (by rw [h.ck.nc]; decide) (win3 m)
  rw [← wl3] at hw3
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have qnw := (qO.2 (by omega)).2.2.2.1
  unfold NoWrap at qnw
  have e0 : (wptr m B 3).toNat = B.Q.toNat + 8 * wpos0 (nv m) (ncol m) 3 := by
    rw [wptr3, toNat_add_ofNat _ _ (by omega)]
  unfold cnOut
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end X86.Pilot.LayoutBuild
