module

public import X86.Pilot.WhirCommitPDMTG
public import X86.Pilot.WhirCommitPDMTWalks
public import X86.Pilot.GrowNNOne
public import X86.Pilot.WdcRgKit
public import X86.Code.F.Grow_one_18
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: room for the push

`tC` (`TCOk`): from `D564`, `w564` tests the levels' capacity against `n`: below it to the push (`P569`); at it
`grow_one` (`GrowOne.PreNN 8 24`, `Par.grow`) and `w568`, to the push.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDMTWalks

@[expose] public section

/-- `RawVec<Vec<[u8; 32]>>::grow_one`. -/
def g18L : Label := X86.Code.F.Grow_one_18.sym

section
variable [XHost] [AllocModel]

/-- **Room for the push.** -/
theorem tC {SX k : Nat} (hp : Placed code k) (hg : Spec (Labels.label g18L) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24))
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {n : Nat} {st : MachineState}
    (hD : D564 SX k m n st) : Eventually stepX (P569 SX k m n) st := by
  have g := geo hpre (by omega)
  have hPar := hD.par
  have hL := hPar.lv
  have hrg := hD.rg
  have hk := hL.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hrg.rsp.trans (G_B0 m)
  have hn1 := hL.n1
  have hnl := hPar.nld
  have hld := (cwN hpre).ld
  have hcap := hL.cap
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 568)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 128 := by rw [hrg.r12, G_off]
  have hr13 : st.data.regs.get64 .r13 = B0 m + BitVec.ofNat 64 352 := by rw [hrg.r13, G_off]
  have hm : Match E Z549 st.data := by match_with using [Z549] [hr12, hr13, hrsp] [hz0]
  have l32 : E.load 0 32 8 = fw m st.data.dmem 16 := (load_eq rfl hBm (by omega)).trans (fwB m _ 16).symm
  have c16 : (fw m st.data.dmem 16).toNat < 2 ^ 60 := by have := hL.cb; omega
  ok_split w564_ok with k0 sp0 r120 r130 mem0 rg0 k1 di1 sp1 r121 r131 ret1 ww1 rg1
  ok_split w564_ww with wn0 wn8
  wc_open hp w564 hwf hD.pc hm [] as st1 hm1 hc1 hpc1
  · -- below the capacity
    have hc : (SBool.not (.cmp .eq .W64 (.reg .rbp) (.load 0 32 8))).eval E = true := hc1.1
    have hne : n ≠ (fw m st.data.dmem 16).toNat := fun he => by
      simp only [SBool.eval, Sym.eval, l32] at hc
      rw [show E.regs .rbp = BitVec.ofNat 64 n from hrg.rbp, he,
        show BitVec.ofNat 64 (fw m st.data.dmem 16).toNat = fw m st.data.dmem 16 by simp] at hc
      simp [CmpOp.apply] at hc
    have hf1 := frR hm1 hwf wn0 (r := 0) rfl rfl
    have hsame : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
    have hk1 : Kept st.data.dmem st1.data.dmem := fun q hq => by rw [hsame q]; exact hq
    have hcf1 := cf_walk0 hL.fx.cf hm1 hwf wn0 rfl rfl rfl
    have hP1 := hPar.keep hpre (by omega) hcf1 hf1 hk1 (fun q _ => MallocKit.live_eq hf1 (fun i hi hx => by
      obtain ⟨_, hp', _⟩ := hx; simp at hp') q) (fun q hq => by obtain ⟨_, hp', _⟩ := hq; simp at hp')
      (rgOf (MallocKit.live_eq hf1 fun i hi hx => by obtain ⟨_, hp', _⟩ := hx; simp at hp') hk1)
    have fwS : ∀ o, fw m st1.data.dmem o = fw m st.data.dmem o := fun o => word_congr fun i _ => hsame _
    have hkr : ∀ r, r ∈ [Reg64.rbp, .r14, .r15] → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_all hm1 k0 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp)
    refine .done _ ⟨hpc1, hP1, fun u hu j hj => ?_, by rw [fwS]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fwS, ← hD.nodes u hu j hj]; exact word_congr fun i _ => hsame _
    · exact (reg_of hm1 sp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [hkr .r14 (by simp)]; exact hrg.r14
    · rw [hkr .rbp (by simp)]; exact hrg.rbp
    · rw [reg_of hm1 r120]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm
    · rw [reg_of hm1 r130]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
    · rw [hkr .r15 (by simp), fwS]; exact hrg.r15
  · -- at the capacity: `grow_one`
    have hc : (SBool.not (.cmp .eq .W64 (.reg .rbp) (.load 0 32 8))).eval E = false := hc1.1
    have heq : (fw m st.data.dmem 16).toNat = n := by
      simp only [SBool.eval, Sym.eval, l32] at hc
      rw [show E.regs .rbp = BitVec.ofNat 64 n from hrg.rbp] at hc
      simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
      rw [← hc]; exact tnl (by omega)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hcf1 := cf_walk0 hL.fx.cf hm1 hwf ww1 rfl rfl rfl
    have hlv1 := lim_live hpre (by omega) (lim := [(0, 8, 16)]) rfl hf1
    have hX1 : ∀ q, (∃ p ∈ [(0, 8, 16)], (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) →
        Xf SX m q ∧ NotLv SX m n st.data.dmem q ∧ NotPar m q := fun q hq => by
      obtain ⟨h1, h2⟩ := lim_notLv hpre (by omega) hL (lim := [(0, 8, 16)]) rfl hq
      refine ⟨h1, h2, fun o ho hx => ?_⟩
      obtain ⟨p, hp', a1, a2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' ho
      subst hp'
      rcases ho with rfl | rfl | rfl <;> (dsimp only at a1 a2; omega)
    have hP1 := hPar.keep hpre (by omega) hcf1 hf1 hk1 (fun q _ => hlv1 q) hX1 (rgOf hlv1 hk1)
    have fwS1 : ∀ o, 16 ≤ o → o + 8 ≤ 1152 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 =>
      fw_lim hBn hf1 h2 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
    have hpb := hPar.pb
    have hpos : 0 < 32 * 2 ^ ((argsOf m).ld - n) := by have := Nat.two_pow_pos ((argsOf m).ld - n); omega
    have hpo := blk_out hpre hpb hpos
    have pnw := hpb.nw
    unfold NoWrap at pnw
    have hnodes1 : Nodes m n st1.data.dmem := fun u hu j hj => by
      rw [fwS1 120 (by omega) (by omega), ← hD.nodes u hu j hj]
      refine hf1.word fun i hi hx => ?_
      obtain ⟨p, hp', a1, a2⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only at a1 a2
      have : 32 * u + 8 * j + i < 32 * 2 ^ ((argsOf m).ld - n) := by omega
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at a1 a2
      omega_only [a1, a2, hpo, this, g.hB, g.hW, g.sp, hSX]
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 sp1).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    have hsel : GrowOne.selfOf st1.data = G m + BitVec.ofNat 64 16 := by
      unfold GrowOne.selfOf; rw [reg, reg_of hm1 di1]; exact (eval_ptr (sz := 1168) rfl 32).trans (G_off m 16).symm
    have hL1 := hP1.lv
    have h16 : fw m st1.data.dmem 16 = fw m st.data.dmem 16 := fwS1 16 (by omega) (by omega)
    have hcapOf : GrowOne.capOf st1.data = n := by
      unfold GrowOne.capOf; rw [hsel]; show (fw m st1.data.dmem 16).toNat = n; rw [h16, heq]
    have hptr : GrowOne.ptrOf st1.data = fw m st1.data.dmem 24 := by
      unfold GrowOne.ptrOf; rw [hsel, BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
    have hlbN : Blk m.dmem st1.data.dmem (fw m st1.data.dmem 24) (n * 24) := by
      have := hL1.lb; rwa [h16, heq, Nat.mul_comm] at this
    have lnw := hlbN.nw
    unfold NoWrap at lnw
    have hlo := blk_out hpre hlbN (by omega)
    have gW : (GrowOne.W st1.data).toNat = (B0 m).toNat + 8 - (stack + 216) := by
      unfold GrowOne.W; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
    obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hL1.fx.cf.kept (b := GrowOne.W st1.data) (n := stack + 224)
      (by omega_only [gW, g.hB, g.hW, g.sp, hS]) (by omega_only [gW, g.hB, g.hW, g.sp, hS])
    obtain ⟨hBm1, -⟩ := frame_ok hpre (by omega) hL1.fx.cf.kept
    have f32 := frame_part hBm1 hBn (Kept.refl _) (o := 32) (n := 16) (by omega) (by omega)
    have e32 : (B0 m + BitVec.ofNat 64 32).toNat = (B0 m).toNat + 32 := frame_nat hBn (by decide)
    have hG16 : G m + BitVec.ofNat 64 16 = B0 m + BitVec.ofNat 64 32 := G_off m 16
    have hpreG : GrowOne.PreNN 8 24 st1.data := by
      refine ⟨⟨?_, ?_, ?_, wM, wN, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, hL1.fx.cf.df.trans hpre.df⟩, ?_⟩
      · rw [hcapOf]; omega
      · rw [hs1, e8]; omega_only [g.hB, g.sp, hS]
      · rw [hs1, e8]; omega_only [hz0]
      · unfold Apart; rw [gW]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
      · rw [hsel, hG16]; exact f32.1
      · rw [hsel, hG16]; exact f32.2
      · rw [hsel, hG16]; unfold Apart; rw [e32]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
      · rw [hsel, hG16]; unfold Apart; rw [e32, gW]; omega_only [g.hB, g.sp, hS]
      · rw [hcapOf, hptr]
        refine ⟨hlbN.ne, hlbN.lv, hlbN.map, hlbN.nw, hlbN.rg, ?_, ?_⟩
        · unfold Apart; rw [gW]; omega_only [hlo, g.hB, g.hW, g.sp, hS]
        · rw [hsel, hG16]; unfold Apart; rw [e32]; omega_only [hlo, g.hB, g.hW, g.sp, hS]
      · unfold GrowOne.newCap GrowAmortized.minNZ
        rw [hcapOf, show (if (24 : Nat) = 1 then 8 else if (24 : Nat) < 1025 then 4 else 1) = 4 from rfl]
        omega
    refine call_leaf hpc1 hg hpreG fun st2 hpc2 hsp2 hq => ?_
    have hrgG : RegInv st1.data.dmem → RegInv st2.data.dmem := fun r =>
      Reg0Alloc.regInv_grow r hpreG.pre hq (by decide)
    obtain ⟨hc2, hMv, hfr2, hsv2⟩ := hq
    have hosz : GrowOne.osz 24 st1.data = n * 24 := by unfold GrowOne.osz; rw [hcapOf]; simp; omega
    have hncv : GrowOne.newCap 24 st1.data = max 4 (max (2 * n) (n + 1)) := by
      unfold GrowOne.newCap GrowAmortized.minNZ; rw [hcapOf]; rfl
    have h24' : GrowOne.selfOf st1.data + BitVec.ofNat 64 8 = G m + BitVec.ofNat 64 24 := by
      rw [hsel, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hsel, hncv] at hc2
    rw [hptr, hosz, h24', hncv] at hMv
    rw [h24', hsel, hptr, hosz, hncv] at hfr2
    rw [hptr, hosz] at hsv2
    obtain ⟨hP2, hN2, hgt2⟩ := Par.grow hpre (by omega) hP1 hnodes1 (by rw [h16, heq]) (Wg := GrowOne.W st1.data)
      (nW := stack + 216) (fun q hq => by
        rw [inRange_iff (by omega_only [gW, g.hB, g.sp, hS, g.w0, g.hW]), gW] at hq
        exact ⟨by omega_only [hq, g.hB, g.hW, g.sp, hS], by omega_only [hq, g.hB, g.hG, g.sp, hS]⟩)
      (nc := max 4 (max (2 * n) (n + 1))) (by omega) (by omega) hc2 hMv hfr2 (fun q h1 h2 => hsv2.2.1 q h1 h2)
      hsv2.2.2 hrgG
    -- back from `grow_one`: `w568`
    obtain ⟨hBm2, -⟩ := frame_ok hpre (by omega) hP2.lv.fx.cf.kept
    let E2 := Env.ofMachine st2.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 568)).toBitVec
    have hwf2 : E2.WF := by env_with [⟨hBm2, hBn⟩] [hBn']
    have hsp2' : rspOf st2.data = B0 m + BitVec.ofNat 64 16 := by
      rw [hsp2, hs1, BitVec.add_assoc]; rfl
    have hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hsv2.1
    have r12' : st2.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 128 := by
      rw [hcs2 .r12 rfl, reg_of hm1 r121]; exact eval_ptr (sz := 1168) rfl 128
    have r13' : st2.data.regs.get64 .r13 = B0 m + BitVec.ofNat 64 352 := by
      rw [hcs2 .r13 rfl, reg_of hm1 r131]; exact eval_ptr (sz := 1168) rfl 352
    have hm2 : Match E2 Z549 st2.data := by match_with using [Z549] [r12', r13', hsp2'] [hz0]
    ok_split w568_ok with k3 r153 sp3 r123 r133 mem3 rg3
    wc_open hp w568 hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
    have hf3 := frR hm3 hwf2 wn8 (r := 0) rfl rfl
    have hsame : ∀ q, st3.data.dmem.get? q = st2.data.dmem.get? q := fun q => hf3 q fun ⟨_, hp', _⟩ => by simp at hp'
    have hcf3 := cf_walk0 hP2.lv.fx.cf hm3 hwf2 wn8 rfl rfl rfl
    have hP3 := hP2.keep hpre (by omega) hcf3 hf3 (fun q hq => by rw [hsame q]; exact hq)
      (fun q _ => MallocKit.live_eq hf3 (fun i hi hx => by obtain ⟨_, hp', _⟩ := hx; simp at hp') q)
      (fun q hq => by obtain ⟨_, hp', _⟩ := hq; simp at hp')
      (rgOf (MallocKit.live_eq hf3 fun i hi hx => by obtain ⟨_, hp', _⟩ := hx; simp at hp')
        fun q hq => by rw [hsame q]; exact hq)
    have fwS : ∀ o, fw m st3.data.dmem o = fw m st2.data.dmem o := fun o => word_congr fun i _ => hsame _
    have hkr : ∀ r, r ∈ [Reg64.rbx, .rbp, .r14] → st3.data.regs.get64 r = st2.data.regs.get64 r := fun r hr =>
      reg_all hm3 k3 hr
    have hkr1 : ∀ r, r ∈ [Reg64.rbx, .rbp, .r14, .r15] → st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 k1 hr
    refine .done _ ⟨hpc3, hP3, fun u hu j hj => ?_, by rw [fwS]; exact hgt2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fwS, ← hN2 u hu j hj]; exact word_congr fun i _ => hsame _
    · exact (reg_of hm3 sp3).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [hkr .r14 (by simp), hcs2 .r14 rfl, hkr1 .r14 (by simp)]; exact hrg.r14
    · rw [hkr .rbp (by simp), hcs2 .rbp rfl, hkr1 .rbp (by simp)]; exact hrg.rbp
    · rw [reg_of hm3 r123]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm
    · rw [reg_of hm3 r133]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
    · rw [reg_of hm3 r153, fwS]
      exact (load_eq rfl hBm2 (by omega)).trans (fwB m _ 24).symm

end

end

end X86.Pilot.WhirCommit
