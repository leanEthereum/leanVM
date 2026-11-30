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

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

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

/-- **The second plan returned** (432). -/
theorem after_plan2 (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState} {env : Env}
    (hA : AtP2 (F := F) K m st st1.data) (hpc : Stop.Ok env k st1 (.call X86.Code.F.Plan.sym 432))
    {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 432) →
      A432 (F := F) K m st.data.dmem (st.data.regs.get64 .rbp) st2 → Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  refine call_leaf hpc hc.plan (plan2Pre hpre hA) fun st2 hpc2 hsp2 hq => cont st2 hpc2 ?_
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hR, hf, hsv, hlv⟩ := hq
  have ha1 : a1 st1.data = fa m 384 := hA.rdi
  have hwr : PlanH.wr st1.data = [(fa m 384, 96)] := by unfold PlanH.wr; rw [ha1]
  rw [hwr] at hf
  have hk00 : Kept m.dmem st.data.dmem := hA.bd.ko
  have hk0 : Kept m.dmem st1.data.dmem := hA.bd.ko.trans hA.k1
  have hkC : Kept st1.data.dmem st2.data.dmem := fun q hq' => hsv.2.1 q (fun ⟨_, h, _⟩ => by simp at h) hq'
  have hlvC : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
    fun q hq' => hlv q hq' fun ⟨_, h, _⟩ => by simp at h
  have hS := frame_safeQ (Kc := Kc) hpre hA.sp
  have hS1 := limQ_safe (d := st.data.dmem) hpre
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hA.sp
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hA.sp, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hA.f1 (by decide)
  have hB2 : Body K m st2 := body_new hpre hA.bd (hA.f1.trans hf) (fun q h => by
      rcases h with h | h
      · have := inLim_le (lo := 24) (hi := 672) (by decide) h
        exact .inl ⟨by omega, by omega⟩
      · rcases h with ⟨r, hr', hin⟩ | b | b | b
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
          subst hr'
          have := slot_in hpre hin
          exact .inl ⟨by omega, by omega⟩
        · exact .inr (.inl b)
        · rw [inRange_iff (by omega), hW] at b
          exact .inl ⟨by omega, by omega⟩
        · refine .inr (.inr ?_)
          cases e : m.dmem.get? q with
          | none => rfl
          | some _ => have := hk0 q (by rw [e]; rfl); rw [b] at this; exact absurd this (by decide))
    (hA.k1.trans hkC) (hsv.2.2.trans hA.df) hsp2'
    fun q hq' => (hlvC q (hk0 q hq')).trans (hlv1 q)
  have hsv1 := hsv.1
  obtain ⟨r, hr', hreg, hfr⟩ := hR
  rw [raw2 hpre hA, lists2 hA] at hr'
  have hrS : rgS F m = r := by unfold rgS; rw [hr']; rfl
  refine ⟨hB2, hk00, hA.k1.trans hkC, hA.rx, fun s hs q hq => ?_, fun q hq => ?_, (hsv1 .rbp rfl).trans hA.rbp,
    (hsv1 .r13 rfl).trans hA.r13, (hsv1 .rbx rfl).trans hA.rbx, (hsv1 .r12 rfl).trans hA.r12,
    (hsv1 .r14 rfl).trans hA.r14,
    (hsv1 .r15 rfl).trans (hA.r15.trans (fwordC hpre hk0 hA.sp hf (by omega) (by omega)).symm), ?_, hA.srt,
    mp_keepQ hpre hA.mp hk0 hS hf hkC hlvC, ?_⟩
  · have h0 : capAt st.data.dmem (fa m 384 + BitVec.ofNat 64 s.1) ≠ 0 := fun e => by
      unfold InRange blkAt at hq; rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hq; omega
    have B := reg_blk hA.rx hs h0
    have hin : InRange (ptrAt st.data.dmem (fa m 384 + BitVec.ofNat 64 s.1))
        (capAt st.data.dmem (fa m 384 + BitVec.ofNat 64 s.1) * s.2) q := by
      unfold blkAt at hq; rwa [ite_eq_right h0] at hq
    have B1 := blk_keep B hA.k1 (hlv1 _)
    rw [hf q fun hx => blk_out0 (safeQ0 hS) B1 hx hin]
    exact hA.f1 q fun hx => blk_out0 (safeQ0 hS1) B hx hin
  · exact (hlvC q (hA.k1 q hq)).trans (hlv1 q)
  · intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧ (p.1 + 8 ≤ 384 ∨ 480 ≤ p.1) := by
      simp only [xws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    exact (fwordC hpre hk0 hA.sp hf ho.1 ho.2).trans (hA.ws p hp)
  · rw [hrS, ← ha1]
    refine ⟨hreg, fun s hs => ?_⟩
    simp only [regVs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · have f := (hfr 0 (List.mem_cons_self ..)).2
      rw [show (if (0 : Nat) < 48 then 64 else 8) = 64 from rfl] at f
      exact newblk_entry hk0 f
    · have f := (hfr 24 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
      rw [show (if (24 : Nat) < 48 then 64 else 8) = 64 from rfl] at f
      exact newblk_entry hk0 f
    · have f := (hfr 48 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
      rw [show (if (48 : Nat) < 48 then 64 else 8) = 8 from rfl] at f
      exact newblk_entry hk0 f
    · have f := (hfr 72 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))).2
      rw [show (if (72 : Nat) < 48 then 64 else 8) = 8 from rfl] at f
      exact newblk_entry hk0 f

end

end X86.Pilot.NodeAggPlan
