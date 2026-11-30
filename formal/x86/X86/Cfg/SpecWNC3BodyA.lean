module

public import X86.Cfg.SpecWNC3BodyKit

/-!
# `product::polynomial`'s fold body, every step's writes confined: the frame steps

The pilot's `s87`, `s127` (`lstep`, `cstep`), `s145`, `s152`, `s186` over `wstepX Alloc.Reg (Wt m)`: the walks write
the frame (`covF`), `memset` frame bytes (`msW`).
-/

namespace X86.Pilot.NC3BodySteps1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyCuts
open X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`memset` of `block`**. -/
theorem s87W {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt
    Memset.Post)
    {BP : MachineData → Prop} : S87W k BP := by
  intro m hpre _ i j d0 sp bp st hB
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hB.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 93)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E NC3BodyWalks1.SB st.data := by match_auto using [NC3BodyWalks1.SB, fr] [hI.rsp, hI.fx.rbp]
  ok_split NC3BodyWalks1.wB_ok with hc hdi hsi hdx hkp hww hrg
  unfold kp at hkp
  walk_leavesWX hp NC3BodyWalks1.wB hwf
    (allWithin_box NC3BodyWalks1.wB NC3BodyWalks1.wB_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre))
        hB.pc hm [] as st1 hm1 hc1 hpc1
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32)]) (by decide) (by decide) (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 10984 := by
    unfold Memset.dst reg; reg_auto []
  have hlen : Memset.len st1.data = 24576 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hz := zoneP hpre
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have h109 := f10984 hpre
  have hnd : NoWrap (F m + BitVec.ofNat 64 10984) 24576 := by unfold NoWrap; rw [h109]; omega_only [hnF]
  have hmd : Mapped st1.data.dmem (F m + BitVec.ofNat 64 10984) 24576 :=
    (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [h109]; omega_only []) (by rw [h109]; omega_only [])).of_kept
      hk1
  have hnz : NoWrap (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 := by
    unfold NoWrap; rw [hz]; omega_only [g1, g2, g3, g4, g5]
  have k0 := hpre.kNw
  unfold NoWrap KN at k0
  have hmz : Mapped st1.data.dmem (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hz]; omega_only [g1]) (by rw [hz]; unfold KN; omega_only [g1, g2, g3, g4]))
      |>.of_kept (hk.trans hk1)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf1⟩
    · rw [hdst, hlen]; exact hmd
    · rw [hdst, hlen]; exact hnd
    · rw [hzone]; exact hmz
    · rw [hzone]; exact hnz
    · rw [hdst, hlen, hzone]; unfold Apart; rw [h109, hz]; omega_only [g1]
    · rw [hsp1, f_add hpre (by decide)]; omega_only [g0]
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) ∧ (Lo m p → Av m p) ∧
        ¬InRange sp 49152 p := fun p h => by
    rw [hdst, hlen, hzone] at h
    exact msetX hpre hB.bk (by decide) (by decide) h
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hms hP
    (fun p h => msW hpre (o := 10984) (n := 24576) (by decide) p (by rw [← hdst, ← hlen, ← hzone]; exact h)) (fun d' hq
        => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hf2 := hf1.trans hq.2.2.1
  refine ⟨hpc2, bk_keep hpre hB.bk hf2 (fun q h => h.elim (fun h => .inl (hX1 q h)) fun h => (hX q h).1)
      (fun q h hl => h.elim (fun h => hA1 q h) fun h => (hX q h).2.2.1 hl) (by rw [rsp_back hsp1 hsp2])
      (by rw [hcs2 .rbp rfl]; exact hrbp1) (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp))
      (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp))
      (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    by rw [hcs2 .r15 rfl, hkp' .r15 (by simp)]; exact hB.r15,
    acc_keep hB.acc hB.bk.snb.nw hf2 fun q h => h.elim (fun h => ?_) fun h => (hX q h).2.2.2⟩
  intro hs
  obtain ⟨b, hb, rfl⟩ := in_off hs
  exact stk_some hpre hI.k0 (hX1 _ h).1 (hB.bk.snb.fresh b hb)

end

end

end X86.Pilot.NC3BodySteps1

namespace X86.Pilot.NC3BodySteps2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface X86.Pilot.NC3BodySteps1
open X86.Pilot.NC3BodyWalks1

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Back from `Layer::state`**: `memset` of `e`. -/
theorem lstepW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt
    Memset.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} (st : MachineState)
    (hR : R127 k c m i j d0 sp bp st) : Eventually (wstepX Alloc.Reg (Wt m)) (M132 k c m i j d0 sp bp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hR.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 132)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SL st.data := by match_auto using [SL, fr] [hI.rsp, hI.fx.rbp]
  ok_split wL_ok with hc hdi hsi hdx h224 hkp hww hrg
  unfold kp at hkp
  walk_leavesWX hp wL hwf
    (allWithin_box wL wL_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hR.pc hm [] as st1 hm1 hc1 hpc1
  unfold NC3Walks.callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 224, 232)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 24, 32), (0, 224, 232)]) (by decide) (by decide) (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 736 := by
    unfold Memset.dst reg; rw [reg_of hm1 hdi]; exact hR.r12
  have hlen : Memset.len st1.data = 10240 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hz := zoneP hpre
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have h736 : (F m + BitVec.ofNat 64 736).toNat = (F m).toNat + 736 := f_add hpre (by decide)
  have hnd : NoWrap (F m + BitVec.ofNat 64 736) 10240 := by unfold NoWrap; rw [h736]; omega_only [hnF]
  have hmd : Mapped st1.data.dmem (F m + BitVec.ofNat 64 736) 10240 :=
    (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [h736]; omega_only []) (by rw [h736]; omega_only [])).of_kept
      hk1
  have hnz : NoWrap (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 := by
    unfold NoWrap; rw [hz]; omega_only [g1, g2, g3, g4, g5]
  have k0 := hpre.kNw
  unfold NoWrap KN at k0
  have hmz : Mapped st1.data.dmem (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hz]; omega_only [g1]) (by rw [hz]; unfold KN; omega_only [g1, g2, g3, g4]))
      |>.of_kept (hk.trans hk1)
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf1⟩
    · rw [hdst, hlen]; exact hmd
    · rw [hdst, hlen]; exact hnd
    · rw [hzone]; exact hmz
    · rw [hzone]; exact hnz
    · rw [hdst, hlen, hzone]; unfold Apart; rw [h736, hz]; omega_only [g1]
    · rw [hsp1, f_add hpre (by decide)]; omega_only [g0]
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) ∧ (Lo m p → Av m p) ∧
        ¬InRange sp 49152 p := fun p h => by
    rw [hdst, hlen, hzone] at h
    exact msetX hpre hR.bk (by decide) (by decide) h
  have hXo : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      p.toNat < (F m).toNat + 24 ∨ (F m).toNat + 736 ≤ p.toNat := fun p h => by
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · rw [inRange_iff hnd, h736] at h; omega_only [h]
    · rw [inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h; omega_only [h, g1]
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hms hP
    (fun p h => msW hpre (o := 736) (n := 10240) (by decide) p (by rw [← hdst, ← hlen, ← hzone]; exact h)) (fun d' hq
        => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hf2 := hf1.trans hq.2.2.1
  have kw : ∀ o, limAv [(0, 24, 32), (0, 224, 232)] o (o + 8) = true → o + 8 ≤ 736 → 24 ≤ o →
      fw m st2.data.dmem o = fw m st.data.dmem o := fun o h1 h2 h3 =>
    fw_keep hpre hf2 (by omega) fun p hp => hp.elim (fun h => limF_av h1 p h) fun h => by have := hXo p h; omega
  refine ⟨hpc2, bk_keep hpre hR.bk hf2 (fun q h => h.elim (fun h => .inl (hX1 q h)) fun h => (hX q h).1)
      (fun q h hl => h.elim (fun h => hA1 q h) fun h => (hX q h).2.2.1 hl) (by rw [rsp_back hsp1 hsp2])
      (by rw [hcs2 .rbp rfl]; exact hrbp1) (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp))
      (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp)) (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp))
      (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    by rw [hcs2 .r15 rfl, hkp' .r15 (by simp)]; exact hR.r15,
    by rw [hcs2 .r12 rfl, hkp' .r12 (by simp)]; exact hR.r12,
    acc_keep hR.acc hR.bk.snb.nw hf2 fun q h => h.elim (fun h => ?_) fun h => (hX q h).2.2.2,
    (kw 152 (by decide) (by decide) (by decide)).trans hR.w152,
    (kw 176 (by decide) (by decide) (by decide)).trans hR.w176,
    (kw 184 (by decide) (by decide) (by decide)).trans hR.w184, ?_⟩
  · intro hs
    obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hR.bk.snb.fresh b hb)
  · rw [fw_keep hpre hq.2.2.1 (o := 224) (by decide) fun p h => by have := hXo p h; omega,
      show fw m st1.data.dmem 224 = _ from hm1.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl
        (show 224 + 8 ≤ 35584 by decide), h224]
    exact hR.rax

/-- **The rows' counters**: from 132 to row 0's head. -/
theorem cstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} (st : MachineState) (hM : M132 k c m i j d0 sp bp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (H145 k c m i j d0 sp bp 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hM.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 38400 := hM.r15
  have hm : Match E SR st.data := by match_auto using [SR, fr] [hI.rsp, hI.fx.rbp, hr15]
  ok_split wR_ok with hf hrax hrcx hr15 h160 h168 h216 hkp hww hrg
  unfold kp at hkp
  walk_leavesWX hp wR hwf
    (allWithin_box wR wR_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hM.pc hm []
  unfold frOk at hf
  ok_split hf with hsp hbp
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hX1 : ∀ p, limF m [(0, 160, 176), (0, 216, 224)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 160, 176), (0, 216, 224)]) (by decide) (by decide) (by decide)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym NC3BodyWalks1.wR.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have kw : ∀ o, limAv [(0, 160, 176), (0, 216, 224)] o (o + 8) = true → o + 8 ≤ 35584 →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf1 h2 fun p hp => limF_av h1 p hp
  have hbk := bk_keep hpre hM.bk hf1 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  refine .done _ ⟨hpc', ⟨⟨hbk, (kw 152 (by decide) (by decide)).trans hM.w152, by rw [hW 160 (by decide), h160]; rfl,
      by rw [hW 168 (by decide), h168]; rfl, (kw 176 (by decide) (by decide)).trans hM.w176,
      (kw 184 (by decide) (by decide)).trans hM.w184, by rw [hW 216 (by decide), h216]; rfl⟩,
    acc_keep hM.acc hM.bk.snb.nw hf1 fun q h hs => ?_, (kw 224 (by decide) (by decide)).trans hM.w224⟩,
    by decide, reg_of hm' hrcx, reg_of hm' hrax, (hkp' .r12 (by simp)).trans hM.r12, bitsT_zero⟩
  obtain ⟨b, hb, rfl⟩ := in_off hs
  exact stk_some hpre hI.k0 (hX1 _ h).1 (hM.bk.snb.fresh b hb)

/-- **From `Layer::state` to row 0's head**. -/
theorem s127W {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt
    Memset.Post)
    {BP : MachineData → Prop} : S127W k BP := fun _ hpre _ _ _ _ _ _ st hR =>
  Eventually.bindWX (lstepW hp hms hpre st hR) fun st1 h1 => cstepW hp hpre st1 h1

end

end

end X86.Pilot.NC3BodySteps2

namespace X86.Pilot.NC3BodySteps4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyWalks2

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Row `r`'s head**: its counters, to step 0's head. -/
theorem s145W {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} : S145W k BP := by
  intro m hpre _ i j d0 sp bp r st hH
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SH st.data := by match_auto using [SH, fr] [hI.rsp, hI.fx.rbp]
  ok_split wH_ok with hf hrcx hkp h192 h104 h200 hww hrg
  unfold kp at hkp
  walk_leavesWX hp wH hwf
    (allWithin_box wH wH_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hH.pc hm []
  unfold frOk at hf
  ok_split hf with hsp hbp
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hX1 : ∀ p, limF m [(0, 104, 112), (0, 192, 208)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 104, 112), (0, 192, 208)]) (by decide) (by decide) (by decide)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .rax], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wH.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have kw : ∀ o, limAv [(0, 104, 112), (0, 192, 208)] o (o + 8) = true → o + 8 ≤ 35584 →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf1 h2 fun p hp => limF_av h1 p hp
  have hbk := bk_keep hpre hH.kr.kt.bk hf1 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  have hacc := acc_keep hH.kr.acc hH.kr.kt.bk.snb.nw hf1 fun q h hs => by
    obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.snb.fresh b hb)
  refine .done _ ⟨hpc', kr_of hH.kr hbk (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide)) hacc,
    hH.lr, by decide, (hkp' .rax (by simp)).trans hH.rax, (hkp' .r12 (by simp)).trans hH.r12,
    by rw [hW 104 (by decide), h104]; rfl, ?_, by rw [hW 200 (by decide), h200]; exact hH.rax,
    bitsT_keep hH.bits (.inl (by have := hH.lr; omega)) hH.kr.kt.bk.bnb.nw hf1 fun q h hs => by
      obtain ⟨b, hb, rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.bnb.fresh b hb)⟩
  rw [hW 192 (by decide), h192]
  show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
  rw [hH.rcx, add1]

end

end

end X86.Pilot.NC3BodySteps4

namespace X86.Pilot.NC3BodyS152

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS152Walks

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Step `z`'s positions**: from its head to its first `embed_run`'s. -/
theorem s152W {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} : S152W k BP := by
  intro m hpre _ i j d0 sp bp r z st hH
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hH.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SPos st.data := by match_auto using [SPos, fr] [hI.rsp, hI.fx.rbp]
  ok_split wPos_ok with hf hr15 hkp h208 hpos hww hrg
  unfold kp at hkp
  walk_leavesWX hp wPos hwf
    (allWithin_box wPos wPos_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hH.pc hm []
  unfold frOk at hf
  ok_split hf with hsp hbp
  have hf1 := frW hm' hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hX1 : ∀ p, limF m [(0, 208, 216), (0, 256, 296), (0, 320, 360)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hA1 := av_lim (m := m) (lim := [(0, 208, 216), (0, 256, 296), (0, 320, 360)]) (by decide) (by decide)
    (by decide)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wPos.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
  have kw : ∀ o, limAv [(0, 208, 216), (0, 256, 296), (0, 320, 360)] o (o + 8) = true → o + 8 ≤ 35584 →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
    fw_keep hpre hf1 h2 fun p hp => limF_av h1 p hp
  have hbk := bk_keep hpre hH.kr.kt.bk hf1 (fun q h => .inl (hX1 q h)) (fun q h _ => hA1 q h)
    ((reg_of hm' hsp).trans (eval_ptr rfl 32)) ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm))
    (hkp' .rbx (by simp)) (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
  have hacc := acc_keep hH.kr.acc hH.kr.kt.bk.snb.nw hf1 fun q h hs => by
    obtain ⟨b, hb, rfl⟩ := in_off hs
    exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.snb.fresh b hb)
  have hrax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (jsN r z 0) := hH.rax
  refine .done _ ⟨hpc', ⟨kr_of hH.kr hbk (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide)) hacc,
    hH.lr, hH.lz, (kw 192 (by decide) (by decide)).trans hH.w192, (kw 200 (by decide) (by decide)).trans hH.w200,
    by rw [hW 208 (by decide), h208]; exact hrax, fun c hc => ?_⟩, by decide, reg_of hm' hr15,
    by rw [hkp' .r12 (by simp), hH.r12], (kw 104 (by decide) (by decide)).trans hH.w104,
    fun _ h => absurd h (Nat.not_lt_zero _),
    bitsT_keep hH.bits (.inl (by have := hH.lr; have := hH.lz; omega)) hH.kr.kt.bk.bnb.nw hf1 fun q h hs => by
      obtain ⟨b, hb, rfl⟩ := in_off hs
      exact stk_some hpre hI.k0 (hX1 _ h).1 (hH.kr.kt.bk.bnb.fresh b hb)⟩
  rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hpos c (List.mem_range.mpr hc))]
  exact pS_eval hrax c

end

end

end X86.Pilot.NC3BodyS152

namespace X86.Pilot.NC3BodyS186

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit
open X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface X86.Pilot.NC3BodyS186Walks

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Run `x`'s head**: the bounds check, the chunk and the rows, to pack 0's head. -/
theorem s186W {k : Nat} (hp : Placed code k) {BP : MachineData → Prop} : S186W k BP := by
  intro m hpre _ i j d0 sp bp r z x st hH
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.kr.kt.bk.it
  have hk := hI.fx.cf.kept
  have hx := hH.lx
  have hr := hK.lr
  have hz := hK.lz
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  obtain ⟨lv, hw, hall⟩ := wX_some hx
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SXr x) st.data := by match_auto using [SXr, fr] [hI.rsp, hI.fx.rbp, hH.rdx]
  have hjs : E.load 0 (256 + 8 * x) 8 = BitVec.ofNat 64 (jsN r z x) := by
    rw [load_eq rfl hmF (by omega)]
    exact hK.pos x hx
  have h56 : E.load 0 56 8 = bp := by
    rw [load_eq rfl hmF (by decide)]
    exact hK.kr.kt.bk.w56
  have h216 : E.load 0 216 8 = 200 := by
    rw [load_eq rfl hmF (by decide)]
    exact hK.kr.kt.w216
  have hjv : (jsS x).eval E = BitVec.ofNat 64 (40 * r + z + 8 * x) := by
    show BinOp.apply .shr .W64 (E.load 0 (256 + 8 * x) 8) (BitVec.ofNat 64 3) = _
    rw [hjs, js_shr hr hz hx]
  refine walk_casesWX hp hw hwf (fun lf hl => ?_) (fun lf hlf => mem_of_allOf (allWithin_box hw (wX_w x hx) (r := 0)
      (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hlf) hH.pc hm fun lf hl st' ⟨hm', hc, hpc'⟩ => ?_
  · have h := hall lf hl
    unfold xLeaf at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]; trivial
    · unfold okC at h
      ok_split h with hst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      rw [hst]; trivial
  have h := hall lf hl
  unfold xLeaf at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2] at hc
    have h1 := hc.1
    change (!(CmpOp.apply .ult .W64 ((jsS x).eval E) (E.load 0 216 8))) = true at h1
    rw [hjv, h216] at h1
    have hlt : (BitVec.ofNat 64 (40 * r + z + 8 * x)).ult (BitVec.ofNat 64 200) = true := by
      rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [CmpOp.apply, low_W64] at h1
    rw [show (200 : BitVec 64) = BitVec.ofNat 64 200 from rfl, hlt] at h1
    exact absurd h1 (by decide)
  unfold okC at h
  ok_split h with hst hcd hf0 hax hcx hsi hdi hdx h8 h9 hkp hv hww hrg
  unfold frOk at hf0
  ok_split hf0 with hsp hbp
  unfold kp at hkp
  rw [hst] at hpc'
  have hf1 := frW hm' hwf hww (m := m) (sz := 35584) rfl (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hno : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => by simp at hq
  have hwd : ∀ a, word st'.data.dmem a = word st.data.dmem a := fun a => hf1.word fun _ _ h => hno _ h
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm' hkp hq
  have hvr : ∀ q ∈ [RegMm.mm8, .mm9, .mm10, .mm11, .mm12], st'.data.zmms.get512 q = st.data.zmms.get512 q :=
    fun q hq => hm'.vregs q _ (beq_iff_eq.mp (List.all_eq_true.mp hv q hq))
  have hKz := kz_same hpre hK hf1 ((reg_of hm' hsp).trans (eval_ptr rfl 32))
    ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp)) (hkp' .r13 (by simp))
    (hkp' .r14 (by simp)) hm'.df hk1
  have hrow : ∀ y, (rowP y).eval E = F m + BitVec.ofNat 64 (736 + 2048 * y) := fun y => eval_ptr rfl _
  refine .done _ ⟨hpc', hKz, hx, by decide, reg_of hm' h8, reg_of hm' h9, ?_, (reg_of hm' hsi).trans (hrow x),
    (reg_of hm' hdi).trans (hrow _), (reg_of hm' hdx).trans (hrow _), reg_of hm' hax,
    ⟨(hvr .mm8 (by simp)).trans hH.vr.y8, (hvr .mm9 (by simp)).trans hH.vr.y9, (hvr .mm10 (by simp)).trans hH.vr.y10,
      (hvr .mm11 (by simp)).trans hH.vr.y11, (hvr .mm12 (by simp)).trans hH.vr.y12⟩,
    (hwd _).trans hH.w104, fun c hc n hn l hl => (hwd _).trans (hH.ext c hc n hn l hl),
    fun t w a b c => (hwd _).trans (hH.bits t w a b c)⟩
  rw [reg_of hm' hcx]
  show BinOp.apply .add .W64 (E.load 0 56 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 ((jsS x).eval E)
    (BinOp.apply .mul .W64 ((jsS x).eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) = _
  rw [h56, hjv, rcx_val bp (by omega), js_div hz hx]

end

end

end X86.Pilot.NC3BodyS186
