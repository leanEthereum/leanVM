module

public import X86.Pilot.NodeAggPlan7

/-!
# `Node::__aggregate_with`: the second `Region::plan` returned (432)

`A432`: `Body`, the leanSPHINCS region at 384 (`rgS`), the leanXMSS region as it was at 398 in `d0` (its blocks'
bytes and registry entries kept), its words in RBP, R13 and the frame (`xws`), `MP`. `after_plan2` reaches it.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **At 432.** -/
structure A432 (K : Nat) (m : MachineData) (d0 : DataMem) (P : BitVec 64) (st : MachineState) : Prop where
  bd : Body K m st
  k00 : Kept m.dmem d0
  k0 : Kept d0 st.data.dmem
  x : RegFresh m d0 (fa m 384) (rgX F m)
  xb : ∀ s ∈ regVs, ∀ q, InRange (ptrAt d0 (fa m 384 + BitVec.ofNat 64 s.1))
    (blkAt d0 (fa m 384 + BitVec.ofNat 64 s.1) s.2) q → st.data.dmem.get? q = d0.get? q
  xl : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  rbp : st.data.regs.get64 .rbp = word d0 (fa m 384)
  r13 : st.data.regs.get64 .r13 = word d0 (fa m 400)
  rbx : st.data.regs.get64 .rbx = reg m .rcx
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r14 : st.data.regs.get64 .r14 = fa m 384
  r15 : st.data.regs.get64 .r15 = word st.data.dmem (fa m 312)
  ws : WordsAt st.data.dmem (G m) (xws m d0 P)
  srt : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs
  mp : MP m st.data.dmem P
  rs : RegFresh m st.data.dmem (fa m 384) (rgS F m)

/-- `wQ398`'s frame is safe. -/
theorem limQ_safe (hpre : Pre K Kc F m) {d : DataMem} : SafeQ m d (InLim m limQ) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  simp only [limQ, List.mem_cons, List.not_mem_nil, or_false] at hp
  have : (R0 m).toNat + 24 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 672 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at a b; omega)
  refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
  unfold OkQ BadQ
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only at a b; omega)

/-- **The callee's frame is safe** (`SafeQ`). -/
theorem frame_safeQ (hpre : Pre K Kc F m) {d : MachineData} (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) :
    SafeQ m d.dmem (Frame Kc d [(fa m 384, 96)]) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hsp
  intro q hx
  rcases hx with ⟨r, hr', hin⟩ | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    have := slot_in hpre hin
    exact .inl ⟨win_some hpre (by omega) (by omega), .inr ⟨by omega, by unfold BadQ; omega⟩⟩
  · exact .inr (.inl h)
  · rw [inRange_iff (by omega), hW] at h
    exact .inl ⟨win_some hpre (by omega) (by omega), .inl (by omega)⟩
  · exact .inr (.inr h)

end

end X86.Pilot.NodeAggPlan
