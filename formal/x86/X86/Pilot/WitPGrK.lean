module

public import X86.Pilot.WitPGrind10
public import X86.Pilot.WitPSvUse
public import X86.Pilot.WitPSpec
public import X86.Pilot.LeafBalancePsKit

/-!
# `Witness::prove`'s grind: the kit

The stack as one range (`stkR`); the state at the grind's call agrees with the entry outside the stack
(`a73_same`), keeps the registry (`a73_live`); the hints' and the stream's bytes are the state's (`mk_ps`, `st_ps`);
cut 74 from what the grind's two cases establish (`toA74`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel (Runs Mv)

@[expose] public section

/-- The hints' bytes are the state's. -/
theorem mk_ps {d : DataMem} {p q : BitVec 64} (h : MkBytes d p q) : PsBytes d p q := by
  rcases h with h | h | h
  · exact .inl (StackOpenPs.inR_shift h (by decide))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- The stream's bytes are the state's. -/
theorem st_ps {d : DataMem} {p q : BitVec 64} (h : StBytes d p q) : PsBytes d p q := by
  rcases h with h | h
  · exact .inl (StackOpenPs.inR_shift h (by decide))
  · exact .inr (.inl h)

/-- A header byte past 232 is not among the state's first 232. -/
theorem hdr232 {p q : BitVec 64} {o : Nat} (hn : NoWrap p 280) (ho : 232 ≤ o) (ho2 : o + 24 ≤ 280)
    (h : InRange (at' p o) 24 q) : ¬InRange p 232 q := by
  intro h2
  unfold at' at h
  unfold NoWrap at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff (by omega)] at h2
  omega

/-- Two apart ranges share no byte. -/
theorem nb2 {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n q) : ¬InRange b k q := by
  intro h2
  rw [inRange_iff ha] at h1
  rw [inRange_iff hb] at h2
  unfold Apart at h
  omega

section
variable [XHostV] [AllocModel]

/-- **The stack as one range**: data memory at the entry, not wrapping, apart from the registry. -/
theorem stkR {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K) :
    Mapped m.dmem (Stack K m).1 (Stack K m).2 ∧ NoWrap (Stack K m).1 (Stack K m).2 ∧
      Apart (Stack K m).1 (Stack K m).2 base size := by
  have gm := geo hpre hK
  have hs1 := gm.s1
  have hs2 := gm.s2
  have h0 := gm.h0
  exact stackPart hpre (by omega) (by omega)

/-- **The state at the grind's call** agrees with the entry outside the stack. -/
theorem a73_same {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) : SameOutside m.dmem st.data.dmem (InRange (Stack K m).1 (Stack K m).2) := by
  have gm := geo hpre hK
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  refine a.fr.mono fun q h => ?_
  rcases h with h | h
  · exact stack_in hpre hK (by rw [e24]; omega) (by rw [e24]; omega) h
  · exact stack_in hpre hK (by rw [pb]; omega) (by rw [pb]; omega) h

/-- The registry through a change inside the stack. -/
theorem live_stk {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {d d' : DataMem} (hf : SameOutside d d' (InRange (Stack K m).1 (Stack K m).2)) : ∀ q, live d' q = live d q := by
  obtain ⟨-, sN, sG⟩ := stkR hpre hK
  exact live_eq hf fun i hi h => nb2 sG sN base_nw h (inRange_add base_nw hi)

/-- **Cut 74** from the grind's return: what every cut keeps, the stream and hints apart, the grind's run from the
entry's state, the state's vectors, the frame words from region 0's 24 on kept, the callee-saved registers. -/
theorem toA74 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) {st st2 : MachineState}
    (a : At73 k m st) (hpc2 : st2.pc = Host.addrOf (k + 74)) (bd2 : Body K m st2)
    (sep2 : ∃ dg, Sep K m dg st2.data.dmem)
    (hrun : Runs (Mv.grindE (Prove2Model.grindBits ((shapeOf m).segLog + laneBits))) (psOf m.dmem (psP m)) ()
      (psOf st2.data.dmem (psP m)))
    (pok : PSOk st2.data.dmem (psP m))
    (hw : ∀ o, 56 ≤ o → o + 8 ≤ 87936 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o))
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) (sf : SFr m st2.data.dmem)
    (mks : MkS m st2.data.dmem) : At74 C R K k m st2 := by
  obtain ⟨h1, h2⟩ := run_ok hpre
  have e := WitPSpec.whole_eq (C := C) (R := R) (m := m) (by rw [instOf_length]; exact h1)
    (by rw [cmOf_length]; exact h2)
  have tr0 := WitPSpec.ContW.congr (WitPSpec.ContW.start hpre.run) e
  have tr2 := WitPSpec.ContW.bind tr0 hrun
  have kf : ∀ x, 24 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx1 hx2 => by
    unfold fw
    rw [aG]
    exact hw _ (by omega) hx2
  refine ⟨hpc2, bd2, sep2, ⟨tr2, pok⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, sf, mks⟩
  · exact (kf 336 (by decide) (by decide)).trans a.wd.self
  · exact (kf 184 (by decide) (by decide)).trans a.wd.depth
  · exact (kf 136 (by decide) (by decide)).trans a.wd.seg
  · exact (kf 160 (by decide) (by decide)).trans a.wd.inst
  · exact (kf 208 (by decide) (by decide)).trans a.wd.cmp
  · exact (kf 192 (by decide) (by decide)).trans a.wd.cmn
  · exact (kf 552 (by decide) (by decide)).trans a.wd.sl
  · exact (hcs .r14 rfl).trans a.r14
  · exact (hcs .r15 rfl).trans a.r15
  · exact (hcs .rbx rfl).trans a.rbx
  · exact (hcs .r13 rfl).trans a.r13
  · exact (hcs .rbp rfl).trans a.rbp

end

end

end X86.Pilot.WitPChal
