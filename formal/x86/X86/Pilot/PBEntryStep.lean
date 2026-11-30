module

public import X86.Pilot.PBEntry

/-!
# `coverage::Region::plan`: the entry step

`entry`: walk `w0` (the pushes, the spills), then `sorted_firsts(raw)` by its contract, to `A19`.
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.PBWalks X86.Code.F.Plan
open X86.Pilot.ReplaySc (nin0)

@[expose] public section

variable [AllocModel]

/-- A frame address as a number. -/
theorem fa {m : MachineData} (hpre : Pre m) {o j : Nat} (h : o + j < 320) :
    (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 312 + o + j := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, h]), hB, Nat.add_assoc]

theorem fa0 {m : MachineData} (hpre : Pre m) {o : Nat} (h : o < 320) :
    (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 312 + o := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega_only [hB, h0, h1, h]), hB]

/-- A byte of the frame above its first 16 bytes and outside `out`'s 24 bytes at `o` misses a callee's frame (`out`,
the registry, the window up to the frame's base plus 16, what was not data memory). -/
theorem frame_miss {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) {o j : Nat} (ho : o + 24 ≤ j ∨ j < o)
    (h16 : 16 ≤ j) (hj2 : j < 320) (ho2 : o + 24 ≤ 320) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (B m + BitVec.ofNat 64 o) 24 q ∨ InRange base size q ∨ InRange (W m) (stack + 296) q ∨
      d.dmem.get? q = none) : ¬X (B m + BitVec.ofNat 64 j) := fun hq => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have e := fa0 hpre (o := j) (by omega_only [hj2])
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  rcases hX _ hq with h | h | h | h
  · rw [inRange_iff (by rw [fa0 hpre (by omega_only [ho2])]; omega_only [ho2, h0, h1]),
      fa0 hpre (by omega_only [ho2]), e] at h
    omega_only [h, ho, h0, h1]
  · rw [inRange_iff (by have := base_nw (self := ‹AllocModel›); unfold NoWrap at this; exact this), e] at h
    unfold Apart at hBg
    rw [hB] at hBg
    omega_only [h, hBg, hj2, h0, h1]
  · unfold W at h
    rw [inRange_iff (by rw [hW']; omega_only [h0, h1]), e, hW'] at h
    omega_only [h, h16, h0, h1]
  · have := (hBm.of_kept hk) j hj2
    rw [h] at this
    exact absurd this (by decide)

/-- `frame_miss` for `sorted_firsts`' frame, from a call at the frame's base with `out` at `o`. -/
theorem sf_miss {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    {o j : Nat} (hdi : reg d .rdi = B m + BitVec.ofNat 64 o) (ho : o + 24 ≤ j ∨ j < o) (h16 : 16 ≤ j) (hj2 : j < 320)
    (ho2 : o + 24 ≤ 320) :
    ¬(InRange (Sf.outOf d) 24 (B m + BitVec.ofNat 64 j) ∨ InRange base size (B m + BitVec.ofNat 64 j) ∨
      InRange (winBase d 176 120) (stack + 296) (B m + BitVec.ofNat 64 j) ∨
      d.dmem.get? (B m + BitVec.ofNat 64 j) = none) :=
  frame_miss hpre hk ho h16 hj2 ho2 (X := fun q => InRange (Sf.outOf d) 24 q ∨ InRange base size q ∨
    InRange (winBase d 176 120) (stack + 296) q ∨ d.dmem.get? q = none) fun q hq => by
    unfold Sf.outOf at hq
    rw [hdi, winB hpre hsp] at hq
    exact hq

/-- Through `sorted_firsts`' frame from a call at the frame's base: the memory every point keeps. -/
theorem Mem.sf {m d d' : MachineData} (hpre : Pre m) (h : Mem m d) (hk : Kept m.dmem d.dmem) {o : Nat}
    (ho1 : 16 ≤ o) (ho2 : o + 24 ≤ 312)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange (B m + BitVec.ofNat 64 o) 24 q ∨ InRange base size q ∨
      InRange (W m) (stack + 296) q ∨ d.dmem.get? q = none)) (hkp : Keep d d') : Mem m d' := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  refine ⟨(h.fr.trans hf).mono fun q hq => ?_, fun q hq => (hkp q (hk q hq)).trans (h.keep q hq)⟩
  rcases hq with hq | hq | hq | hq | hq
  · exact hq
  · refine .inr (.inl (frame_in hpre ?_))
    rw [inRange_iff (by rw [fa0 hpre (by omega_only [ho2])]; omega_only [ho2, h0, h1]),
      fa0 hpre (by omega_only [ho2])] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1]), hB]
    omega_only [hq, ho1, ho2, h0, h1]
  · exact .inl hq
  · refine .inr (.inl ?_)
    unfold W at hq ⊢
    rw [inRange_iff (by rw [hW']; omega_only [h0, h1]), hW'] at hq
    rw [inRange_iff (by rw [hW']; omega_only [h0, h1]), hW']
    omega_only [hq]
  · refine .inr (.inr ?_)
    cases hm : m.dmem.get? q with
    | none => rfl
    | some x =>
      have := hk q (by rw [hm]; rfl)
      rw [hq] at this
      exact absurd this (by decide)

omit [AllocModel] in
/-- A block not data memory at `d` is not at the entry either. -/
theorem born_of {m d : MachineData} (hk : Kept m.dmem d.dmem) {q : BitVec 64} (h : d.dmem.get? q = none) :
    m.dmem.get? q = none := by
  cases hm : m.dmem.get? q with
  | none => rfl
  | some x =>
    have := hk q (by rw [hm]; rfl)
    rw [h] at this
    exact absurd this (by decide)

variable [XHost]

/-- **The entry**: to `A19`, through `sorted_firsts(raw)`. -/
theorem entry {k : Nat} (hp : Placed code k) (hsf : Spec (Labels.label sfL) Sf.Pre Sf.Post) {m : MachineData}
    (hpre : Pre m) : Eventually stepX (A19 k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := hpre.al
  let E := Env.ofMachine m [(B m, 320)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S0 m := by
    match_with using [S0] [] [hB, h0, h1, hal]
  ok_split w0_ok with hkp hdx hsi hdi hbp hsp h12 h13 h14 h15 l8 l232 l24 l264 l272 l280 l288 l296 l304 hww hrg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (312 - 8)) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 320) (lo := 8) (hi := 312) rfl (hBn.mono (by decide)) (by decide)
  have hin : ∀ q, InRange (B m + BitVec.ofNat 64 8) (312 - 8) q → InRange (W m) (stack + 600) q := fun q h => by
    refine frame_in hpre ?_
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1]), fa0 hpre (by decide)] at h
    rw [inRange_iff (by omega_only [hB, h0, h1]), hB]
    omega_only [h, h0, h1]
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi h => by
    have := hin _ h
    exact nin0 base_nw hpre.stk.wNw hpre.stk.wG.symm (by omega_only []) hi this
  have hM1 : Mem m st1.data := (Mem.refl m).walk hf1 hin hl1
  have hw : ∀ o, o + 8 ≤ 320 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 320) (by rw [hrg]; rfl) rfl ho
  have hret : word st1.data.dmem (B m + BitVec.ofNat 64 312) = word m.dmem (rspOf m) := by
    rw [hf1.word fun j hj h => ?_, B_ret]
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1]), fa0 hpre (by decide),
      fa hpre (by omega_only [hj])] at h
    omega_only [h]
  have hcf : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw 264 (by decide), l264]; rfl
    · rw [hw 272 (by decide), l272]; rfl
    · rw [hw 280 (by decide), l280]; rfl
    · rw [hw 288 (by decide), l288]; rfl
    · rw [hw 296 (by decide), l296]; rfl
    · rw [hw 304 (by decide), l304]; rfl
    · exact hret
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
  have hdi0 : st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 240 := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 240 := hdi0
  have hsi0 : st1.data.regs.get64 .rsi = m.regs.get64 .rdx := by reg_fast [] []
  have hsi1 : reg st1.data .rsi = rawP m := hsi0
  have hdx0 : st1.data.regs.get64 .rdx = m.regs.get64 .rcx := by reg_fast [] []
  have hdx1 : reg st1.data .rdx = reg m .rcx := hdx0
  have hraw := hpre.raw
  obtain ⟨rM, rN, rW, rG⟩ := hraw
  have hnR : (reg st1.data .rdx).toNat = nR m := by rw [hdx1]; rfl
  have hP : Sf.Pre st1.data := by
    have htot := hpre.tot
    have hle := nR_le m
    refine sfPre hpre hk1 hsp1 (hm1.df.trans hpre.stk.df) (o := 240) (by decide) (by decide) hdi1 ?_ ?_ ?_ ?_ ?_
    all_goals try rw [hsi1]
    all_goals rw [hnR]
    · exact rM.of_kept hk1
    · exact rN
    · exact rW
    · exact rG
    · omega_only [htot, hle]
  refine CallFrame.step hcf hpc1 hsf hP (fun d' hq => ⟨hq.2.2.2.1, hq.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp j hj
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨hl1, hl2⟩ : 264 ≤ p.1 ∧ p.1 ≤ 312 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sf_miss hpre hk1 hsp1 hdi1 (.inl (by omega_only [hl1])) (by omega_only [hl1]) (by omega_only [hl2, hj])
      (by decide)
  · obtain ⟨hV, hwd, hkp2, hf2, hsv2⟩ := hq
    unfold Sf.outOf at hV hwd hf2
    rw [hdi1] at hV hwd hf2
    rw [winB hpre hsp1] at hf2
    have hmiss : ∀ o, 16 ≤ o → o + 8 ≤ 240 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1o h2o => hf2.word fun j hj => by
      have h := sf_miss hpre hk1 hsp1 hdi1 (o := 240) (j := o + j) (.inr (by omega_only [h2o, hj]))
        (by omega_only [h1o]) (by omega_only [h2o, hj]) (by decide)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Sf.outOf at h
      rw [hdi1, winB hpre hsp1] at h
      exact h
    have hcl : claims st1.data.dmem (Sf.clOf st1.data) (Sf.nOf st1.data) = rawL m := by
      unfold Sf.clOf Sf.nOf
      rw [hsi1, hnR]
      exact hM1.claimsEq hpre hpre.raw
    refine ⟨hpc2, rsp_back hsp1 hsp2, hcf2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM1.sf hpre hk1 (o := 240) (by decide)
      (by decide) hf2 hkp2, ⟨hV.1, fun i hi => born_of hk1 (hV.2 i hi)⟩, by rw [hwd, hcl]⟩
    · rw [hmiss 232 (by decide) (by decide), hw 232 (by decide), l232]; rfl
    · rw [hmiss 24 (by decide) (by decide), hw 24 (by decide), l24]; rfl
    · show st2.data.regs.get64 .rbp = m.regs.get64 .rdx
      rw [hcs2 _ rfl]; reg_fast [] []
    · show st2.data.regs.get64 .r12 = _
      rw [hcs2 _ rfl]; reg_fast [] []
    · show st2.data.regs.get64 .r13 = _
      rw [hcs2 _ rfl]; reg_fast [] []
    · show st2.data.regs.get64 .r14 = _
      rw [hcs2 _ rfl]; reg_fast [] []
    · show st2.data.regs.get64 .r15 = _
      rw [hcs2 _ rfl]; reg_fast [] []

end

end X86.Pilot.PB
