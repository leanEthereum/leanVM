module

public import X86.Pilot.NC3BodySteps1

/-!
# `product::polynomial`'s pool task (`New_call_3`): from `Layer::state` to row 0's head

Back from `Layer::state` (127): the block to frame word 224, `memset` of `e` (frame 736, 10240 bytes); back from it
(132): the rows' counters, to row 0's head (145) (`s127`).
-/

namespace X86.Pilot.NC3BodySteps2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyIface X86.Pilot.NC3BodySteps1
open X86.Pilot.NC3BodyWalks1

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem bitsT_zero {m : MachineData} {j : Nat} {d : DataMem} {bp : BitVec 64} : BitsT m j d bp 0 0 :=
  fun _ _ h0 _ h => by omega

/-- Back from `memset` of `e` (132). -/
structure M132 (k : Nat) (c : Cf) (m : MachineData) (i j : Nat) (d0 : DataMem) (sp bp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 132)
  bk : Bk c m i j d0 sp bp st
  r15 : st.data.regs.get64 .r15 = 38400
  r12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 736
  acc : Acc c m i (j - loN m i) st.data.dmem sp
  w152 : fw m st.data.dmem 152 = BitVec.ofNat 64 (j + 1)
  w176 : fw m st.data.dmem 176 = mN m
  w184 : fw m st.data.dmem 184 = mpP m
  w224 : fw m st.data.dmem 224 = blkT m j

/-- **Back from `Layer::state`**: `memset` of `e`. -/
theorem lstep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64} (st : MachineState)
    (hR : R127 k c m i j d0 sp bp st) : Eventually stepX (M132 k c m i j d0 sp bp) st := by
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
  walk_leaves hp wL hwf hR.pc hm [] as st1 hm1 hc1 hpc1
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
  refine CallFrame.step (env := E) hF1.cf hpc1 hms hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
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
theorem cstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem}
    {sp bp : BitVec 64} (st : MachineState) (hM : M132 k c m i j d0 sp bp st) :
    Eventually stepX (H145 k c m i j d0 sp bp 0) st := by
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
  walk_leaves hp wR hwf hM.pc hm []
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
theorem s127 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {BP : MachineData → Prop} : S127 k BP := fun _ hpre _ _ _ _ _ _ st hR =>
  Eventually.bind (lstep hp hms hpre st hR) fun st1 h1 => cstep hp hpre st1 h1

end

end X86.Pilot.NC3BodySteps2
