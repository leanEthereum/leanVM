module

public import X86.Pilot.DRdS139c

/-!
# `round`: the cut after `messages.reserve(2)` (154)

`rs1_grown`: the messages with room for two more, their elements kept; `rs1_post`: `A154` from the call's state and
`reserve`'s postcondition.
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- **The messages grown** to hold two more. -/
theorem rs1_grown (hG : HdrG K) (hpre : Pre K m) {d d' : MachineData} (h : R1 K m d) (hq : Reserve.Post 8 16 d d') :
    Grown m d'.dmem (msOf m) 2 := by
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  have hv := hpre.rd.vec (msOf m) (by simp [hdrs])
  have hle := hv.le
  have hlen := rs1_len hG hpre h hq
  by_cases hg : Reserve.grows d
  · obtain ⟨hc, hM, -⟩ := hq.2.1 hg
    rw [vp, vo, vs] at hM
    rw [vs] at hc
    obtain ⟨n1, n2⟩ := newCap_ok hG hpre h hg
    have hcap : capAt d'.dmem (msOf m) = Reserve.newCap 16 d := by
      unfold capAt; rw [hc, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨⟨by rw [hlen, hcap]; omega, by rw [hcap]; omega, fun _ => ?_⟩, hlen, by rw [hlen, hcap]; exact n1, ?_⟩
    · rw [hcap]
      refine ⟨hM.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.1, hM.2.1, hM.2.2.2.1, ?_⟩
      exact apart_of_out hM.2.1 (by omega) (by decide) fun i hi =>
        hM.not_new (h.cf.kept _ ((hpre.rd.hMap _ (by simp [hdrs])).1 i hi))
          (layOut (lay0 hpre) (i := 1) (j := 7) (by decide) rfl rfl (inR_self (ms_nw hpre) hi))
    · show elV d'.dmem (ptrAt d'.dmem (msOf m)) (lenAt d'.dmem (msOf m)) =
        elV m.dmem (ptrAt m.dmem (msOf m)) (lenAt m.dmem (msOf m))
      rw [hlen]
      refine elV_shift fun i hi => ?_
      have hc0 : capAt m.dmem (msOf m) ≠ 0 := by omega
      have hb : blkAt m.dmem (msOf m) 16 = capAt m.dmem (msOf m) * 16 := by
        unfold blkAt; rw [ite_eq_right (show ¬capAt m.dmem (msOf m) = 0 from hc0)]
      refine (hM.2.2.2.2.2.1 i (Nat.lt_min.mpr ⟨by rw [hb]; omega, by omega⟩)).trans ?_
      exact p1_ix hpre h.p1 (i := 7) (by decide) (by decide) rfl
        (inR_self (msB_nw hpre) (by show i < blkAt m.dmem (msOf m) 16; rw [hb]; omega))
  · have h0 := rs1_hdrN hpre h hq hg (o := 0) (by decide)
    rw [BitVec.add_zero] at h0
    have hp : ptrAt d'.dmem (msOf m) = ptrAt m.dmem (msOf m) := rs1_hdrN hpre h hq hg (o := 8) (by decide)
    have hc : capAt d'.dmem (msOf m) = capAt m.dmem (msOf m) := by unfold capAt; rw [h0]
    refine ⟨hv.keep h0 hp hlen (fun q => ((hq.1 hg).1 q).trans (p1_live hpre h.p1 q))
      (h.cf.kept.trans (rs1_keptN hpre h hq hg)), hlen, ?_, ?_⟩
    · unfold Reserve.grows at hg
      rw [va] at hg
      have hc0 : (word d.dmem (Reserve.selfOf d + BitVec.ofNat 64 16)).toNat ≤
          (word d.dmem (Reserve.selfOf d)).toNat := by
        have e1 : (word d.dmem (Reserve.selfOf d)).toNat = Reserve.capOf d := rfl
        have e2 : (word d.dmem (Reserve.selfOf d + BitVec.ofNat 64 16)).toNat = Reserve.lenOf d := rfl
        rw [e1, e2, vc, vl]; exact hle
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hc0)] at hg
      have e1 : (word d.dmem (Reserve.selfOf d)).toNat = capAt m.dmem (msOf m) := vc
      have e2 : (word d.dmem (Reserve.selfOf d + BitVec.ofNat 64 16)).toNat = lenAt m.dmem (msOf m) := vl
      rw [e1, e2] at hg
      rw [hlen, hc]
      omega
    · show elV d'.dmem (ptrAt d'.dmem (msOf m)) (lenAt d'.dmem (msOf m)) =
        elV m.dmem (ptrAt m.dmem (msOf m)) (lenAt m.dmem (msOf m))
      rw [hlen, hp]
      refine elV_shift fun i hi => ?_
      have hc0 : capAt m.dmem (msOf m) ≠ 0 := by omega
      have hb : blkAt m.dmem (msOf m) 16 = capAt m.dmem (msOf m) * 16 := by
        unfold blkAt; rw [ite_eq_right (show ¬capAt m.dmem (msOf m) = 0 from hc0)]
      have hin : InRange (blkR m.dmem (msOf m) 16).1 (blkR m.dmem (msOf m) 16).2
          (ptrAt m.dmem (msOf m) + BitVec.ofNat 64 i) :=
        inR_self (msB_nw hpre) (by show i < blkAt m.dmem (msOf m) 16; rw [hb]; omega)
      refine ((hq.1 hg).2 _ ?_).trans (p1_ix hpre h.p1 (i := 7) (by decide) (by decide) rfl hin)
      exact r1_notRW hpre h (r1_outW hpre (layOut (lay0 hpre) (i := 7) (j := 5) (by decide) rfl rfl hin))

omit [XHostV] [AllocModel] in
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 32 ≤ p.1 ∧ p.1 ≤ 152 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **`A154`** from `reserve(2)`'s call and its postcondition. -/
theorem rs1_post (hG : HdrG K) (hpre : Pre K m) {k : Nat} {st1 st2 : MachineState} (h : R1 K m st1.data)
    (hq : Reserve.Post 8 16 st1.data st2.data) (hpc2 : st2.pc = Host.addrOf (k + 154))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) : A154 k K m st2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨vs, vc, vp, vl, vo, va⟩ := r1_vals hpre h
  have hS := hq.2.2
  have hfr : ∀ p ∈ ws m, ∀ j < 8,
      st2.data.dmem.get? (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := fun p hp j hj => by
    obtain ⟨o1, o2⟩ := ws_off hp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    exact rs1_fr hpre h hq (by rw [e]; omega) (by rw [e]; omega)
  have hmsB : blkR m.dmem (msOf m) 16 ∈ blks m := by simp [blks, hdrs]
  refine ⟨hpc2, ⟨by rw [hsp2, h.rsp, ← add_ofNat_add], ⟨fun p hp => ?_, hS.2.2.trans h.cf.df,
    fun q hq0 hm => hS.2.1 q (fun hin => hq0 ⟨_, hmsB, by rw [vp, vo] at hin; exact hin⟩) (h.cf.kept q hm)⟩,
    ?_, rs1_lay hG hpre h hq, ?_, (hS.1 .r13 rfl).trans h.r13, ?_,
    g0_congr (fun i hi => rs1_self hpre h hq (inR_self hpre.rd.sNw hi)) h.g0⟩, (hS.1 .rbp rfl).trans h.rbp,
    ⟨(hS.1 .r15 rfl).trans h.msgr.r15, (hS.1 .rbx rfl).trans h.msgr.rbx, (hS.1 .r14 rfl).trans h.msgr.r14,
      (hS.1 .r12 rfl).trans h.msgr.r12⟩, rs1_grown hG hpre h hq, ?_⟩
  · exact (word_congr fun j hj => hfr p hp j hj).trans (h.cf.words p hp)
  · refine (h.p1.trans (rs1_frame hpre h hq)).mono fun q hq0 => ?_
    unfold Dty
    rcases hq0 with (h1 | h1) | (h1 | h1 | h1 | h1 | h1)
    · exact .inl h1
    · exact .inr (.inr (.inr (.inr (.inl h1))))
    · exact .inr (.inl ⟨(msOf m, 24), by simp [hdrs], h1⟩)
    · exact .inr (.inr (.inl ⟨_, hmsB, h1⟩))
    · exact .inr (.inr (.inr (.inl h1)))
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      have hW := hpre.rd.stk.wNw
      unfold NoWrap at hW
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (.inr (.inr (.inr (.inr h1))))
  · exact (fsOf_congr fun i hi => rs1_self hpre h hq (inR_self hpre.rd.sNw hi)).trans h.fs
  · refine (word_congr fun j hj => rs1_fr hpre h hq ?_ ?_).trans h.cw
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  · intro r hr i hi
    have hL := lay0 hpre
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rs1_ix hpre h hq (i := 2) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        (by simp [Fx]) (inR_self (layNw hL _ (by simp [Fx])) hi)
    · exact rs1_ix hpre h hq (i := 3) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        (by simp [Fx]) (inR_self (layNw hL _ (by simp [Fx])) hi)
    · exact rs1_ix hpre h hq (i := 4) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        (by simp [Fx]) (inR_self (layNw hL _ (by simp [Fx])) hi)
    · exact rs1_ix hpre h hq (i := 8) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        (by simp [blks, hdrs]) (inR_self (layNw hL _ (by simp [blks, hdrs])) hi)
    · exact rs1_ix hpre h hq (i := 9) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        (by simp [blks, hdrs]) (inR_self (layNw hL _ (by simp [blks, hdrs])) hi)
    · exact rs1_ix hpre h hq (i := 10) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        (by simp [blks, hdrs]) (inR_self (layNw hL _ (by simp [blks, hdrs])) hi)

end

end

end X86.Pilot.DRd.F1
