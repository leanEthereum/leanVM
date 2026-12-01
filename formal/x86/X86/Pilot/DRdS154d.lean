module

public import X86.Pilot.DRdS154c

/-!
# `round`: `A167` from 154, the push and `reserve(0)`
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K k : Nat} {m : MachineData}

/-- **`A167`** from 154, the push's writes and `reserve(0)`'s postcondition. -/
theorem rs2_post (hpre : Pre K m) {st0 st2 : MachineState} {d : MachineData} (hA : A154 k K m st0)
    (hR : R2 K m st0.data d) (hq : Reserve.Post 8 16 d st2.data) (hpc2 : st2.pc = Host.addrOf (k + 167))
    (hsp2 : rspOf st2.data = rspOf d + 8#64) : A167 k K m st2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hZ := rs2_frame hpre hA hR hq
  have hk := rs2_kept hpre hA hR hq
  have hL := hA.h2.lay
  have hlive : ∀ q, live st2.data.dmem q = live st0.data.dmem q :=
    fun q => ((hq.1 (r2_ng hpre hA hR)).1 q).trans (r2_live hpre hA hR q)
  have hn := ms_nw hpre
  have hw : ∀ o, o + 8 ≤ 16 → word st2.data.dmem (msOf m + BitVec.ofNat 64 o) =
      word st0.data.dmem (msOf m + BitVec.ofNat 64 o) := fun o ho =>
    (wordR hn (by omega) fun _ hin => r2_hdrK hpre hA hR hq hin).trans (r2_hdr hpre hA hR ho)
  have h0 := hw 0 (by decide)
  rw [BitVec.add_zero] at h0
  have hb2 : blkR st2.data.dmem (msOf m) 16 = blkR st0.data.dmem (msOf m) 16 := by
    unfold blkR blkAt capAt ptrAt; rw [h0, hw 8 (by decide)]
  have hfw : ∀ o, 24 ≤ o → o + 8 ≤ 160 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st0.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => word_congr fun j hj => by
    have e : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + o + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    exact hZ _ (z2_fr hpre hA (by rw [e]; omega) (by rw [e]; omega))
  refine ⟨hpc2, ⟨by rw [hsp2, hR.rsp, ← add_ofNat_add], ⟨fun p hp => ?_, hq.2.2.2.2.trans (hR.df.trans
    hA.h2.cf.df), fun q h0' hm => hk q (hA.h2.cf.kept q h0' hm)⟩, ?_, by rw [hb2]; exact hL.keep hk hlive, ?_,
    (hq.2.2.1 .r13 rfl).trans ((hR.regs .r13 rfl).trans hA.h2.r13),
    (hfw 24 (by decide) (by decide)).trans hA.h2.cw, g0_congr (fun i hi => hZ _ (z2_ix hpre hA (i := 0) (by decide)
      (by decide) (by decide) rfl (inR_self hpre.rd.sNw hi))) hA.h2.g0⟩, rs2_ms hpre hA hR hq, ?_⟩
  · obtain ⟨o1, o2⟩ := ws_off hp
    exact (hfw p.1 (by omega) (by omega)).trans (hA.h2.cf.words p hp)
  · refine (hA.h2.dty.trans hZ).mono fun q hq0 => ?_
    rcases hq0 with h | h | h | h
    · exact h
    · exact .inr (.inl ⟨(msOf m, 24), by simp [hdrs], h⟩)
    · have hin := slot_in hpre hA h
      have hnb := hL.nb (blkR st0.data.dmem (msOf m) 16) (by simp)
      have hi : (q - (blkR st0.data.dmem (msOf m) 16).1).toNat < (blkR st0.data.dmem (msOf m) 16).2 := hin
      rcases hnb _ hi with h' | h'
      · rw [off_eq] at h'; exact .inr (.inr (.inl h'))
      · rw [off_eq] at h'; exact .inr (.inr (.inr (.inr (.inr h'))))
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      have hW := hpre.rd.stk.wNw
      unfold NoWrap at hW
      rw [inRange_iff (by omega)]
      omega
  · exact (fsOf_congr fun i hi => hZ _ (z2_ix hpre hA (i := 0) (by decide) (by decide) (by decide) rfl
      (inR_self hpre.rd.sNw hi))).trans hA.h2.fs
  · intro r hr i hi
    refine (hZ _ ?_).trans (hA.ut r hr i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact z2_ix hpre hA (i := 2) (by decide) (by decide) (by decide) rfl
        (inR_self (layNw hL _ (by simp [Fx])) hi)
    · exact z2_ix hpre hA (i := 3) (by decide) (by decide) (by decide) rfl
        (inR_self (layNw hL _ (by simp [Fx])) hi)
    · exact z2_ix hpre hA (i := 4) (by decide) (by decide) (by decide) rfl
        (inR_self (layNw hL _ (by simp [Fx])) hi)
    · exact z2_ix hpre hA (i := 7) (by decide) (by decide) (by decide) rfl
        (inR_self (layNw hL _ (by simp)) hi)
    · exact z2_ix hpre hA (i := 8) (by decide) (by decide) (by decide) rfl
        (inR_self (layNw hL _ (by simp)) hi)
    · exact z2_ix hpre hA (i := 9) (by decide) (by decide) (by decide) rfl
        (inR_self (layNw hL _ (by simp)) hi)

end

end

end X86.Pilot.DRd.F1
