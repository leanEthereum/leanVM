module

public import X86.Pilot.LayoutBuildFlFam

/-!
# `cpu::layout::build`: the fill's dispatch precondition

`flPre`: at the fill's dispatch entry (`FlD`), `dispatch`'s precondition over `flF` (`APreRg`): the stack (`dwinS`),
the chunks apart from the window and the registry (`fl_none`) and from each other (`fl_disj`), the tasks' contract
from `FillTasks`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocRg
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem flS_le : flS ≤ stack + 4096 := by unfold flS NC10Model.WIN; omega

/-- **The fill's dispatch precondition.** -/
theorem flPre {D : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} (h : Pre D TP m) {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {d : MachineData}
    (hD : FlD D V m B t Pd pcap T vp d) (hft : FillTasks D TP V) : APreRg D (flF D m V B t) d := by
  have hT := hD.ts
  have hb := hT.bd
  have t6 := hT.t6
  obtain ⟨wStk, wAl, wIn, -, -, wReg⟩ := dwinS h hD.rsp hb.cf.kept flS_le
  have hn := hD.nn
  refine ⟨⟨wStk, wAl, hb.cf.df.trans h.df, fun p hp hx => ?_, fun s e p hs he ho => ?_,
    fun s1 e1 s2 e2 p _ hle _ _ h1 h2 => fl_disj h hb t6 hle h1 h2, wReg, fun p hp hx => ?_,
    (hft m B t Pd pcap T vp d h hD).toA⟩, hft m B t Pd pcap T vp d h hD⟩
  · rcases hx with hr | ho
    · exact hr.2.1 hp
    · have h1 := (wIn p hp).2.1
      rw [(fl_none h hb t6 ho).1] at h1
      exact absurd h1 (by decide)
  · obtain ⟨i, h1, h2, c, hc, hin⟩ := ho
    refine ⟨⟨i, Nat.zero_le _, by omega, c, hc, hin⟩, fun hr => hr.2.2.2 ⟨i, Nat.zero_le _, by omega, c, hc, hin⟩⟩
  · rcases hx with hr | ho
    · exact hr.2.2.1 hp
    · exact (fl_none h hb t6 ho).2.1 hp

end

end

end X86.Pilot.LayoutBuild
