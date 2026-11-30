module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinRing775
import all X86.Pilot.NC35FinRingWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinRing775`

`s775` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinRing775

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7
open X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinRingKit X86.Pilot.NC35FinRingWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **A slice's head** (775 to 782, 775 or 809). -/
theorem s775W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre
    Memcpy.Wt Memcpy.Post) :
    S775W k := by
  intro m hpre hP t d0 A rc rp b n st hC
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hk := hF.bd.k0.trans hF.bd.kp
  have hn := hC.nlt
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 809)).toBitVec
  have hwf : E.WF := envF hpre hk _ _
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.bd.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hcx : 16 * n < 1024 := by omega_only [hn]
  have hrc : (st.data.regs.get64 .rcx).toNat = 16 * n := by
    rw [hC.rcx, BitVec.toNat_ofNat]
    show 16 * n % 2 ^ 64 = 16 * n
    omega_only [hn]
  have hm : Match E W775 st.data := by
    match_with using [W775, SF] [hrsp, hC.rcx] [hal, hcx]
    all_goals (show (st.data.regs.get64 Reg64.rcx).toNat < 1024; omega_only [hrc, hcx])
  have hx0 : (Sym.loadx 0 4800 (.reg .rcx) 8).eval E = slice (rnB m t b) n 0 := by
    show E.load 0 (4800 + (st.data.regs.get64 .rcx).toNat) 8 = _
    rw [hrc, show 4800 + 16 * n = 4768 + 16 * n + 8 * 0 + 32 by omega_only [], ldF hpre hk _ (by omega_only [hn])]
    exact hC.sl n hn 0 (by decide)
  have hx1 : (Sym.loadx 0 4808 (.reg .rcx) 8).eval E = slice (rnB m t b) n 1 := by
    show E.load 0 (4808 + (st.data.regs.get64 .rcx).toNat) 8 = _
    rw [hrc, show 4808 + 16 * n = 4768 + 16 * n + 8 * 1 + 32 by omega_only [], ldF hpre hk _ (by omega_only [hn])]
    exact hC.sl n hn 1 (by decide)
  have hor : (Sym.bin .or .W64 (.loadx 0 4800 (.reg .rcx) 8) (.loadx 0 4808 (.reg .rcx) 8)).eval E =
      slice (rnB m t b) n 0 ||| slice (rnB m t b) n 1 := by
    show BinOp.apply .or .W64 ((Sym.loadx 0 4800 (.reg .rcx) 8).eval E) ((Sym.loadx 0 4808 (.reg .rcx) 8).eval E) = _
    rw [hx0, hx1]; simp only [BinOp.apply, low_W64, ext_W64]
  have hadd : (Sym.bin .add .W64 (.lit 16) (.reg .rcx)).eval E = BitVec.ofNat 64 (16 * (n + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rcx) = _
    rw [hC.rcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega_only [])
  have hl0 : (Sym.lit 0).eval E = 0 := rfl
  have hl1024 : (Sym.lit 1024).eval E = BitVec.ofNat 64 1024 := rfl
  ok_split w775_ok with a0 c0 sp0 kp0 ww0 dx1 si1 di1 sp1 kp1 ww1 rg1 dx2 si2 di2 sp2 kp2 ww2
  walk_openWX hp w775 hwf (allWithin_box w775 w775_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hC.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · -- a zero slice, not the last
    have hz : slice (rnB m t b) n 0 ||| slice (rnB m t b) n 1 = 0 := by
      have h := hc1.2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, hor, hl0, beq_iff_eq] at h
      exact h
    have hne : n + 1 < 64 := Classical.byContradiction fun hc => by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, hadd] at h
      exact h (by rw [show n + 1 = 64 by omega_only [hc, hn]]; rfl)
    have hk1 := hm1.kept hwf
    have h00 := walk0 hm1 hwf ww0
    have hf0 := walkW hpre hm1 hwf ww0 (by decide) (by decide)
    refine .done _ (.inr (.inl ⟨hpc1, fb_win hpre hF hf0 (by decide) hk1 hm1.df
      ((reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 kp0 (.head _)).trans hF.bd.rbp)
      ((reg_all hm1 kp0 (by simp)).trans hF.bd.r15), hC.lt, hne, ?_, (reg_of hm1 c0).trans hadd,
      (reg_all hm1 kp0 (by simp)).trans hC.r10, (reg_all hm1 kp0 (by simp)).trans hC.r12,
      (reg_all hm1 kp0 (by simp)).trans hC.r13, (reg_all hm1 kp0 (by simp)).trans hC.r14,
      fun p hp => (h00 _).trans (hC.wr p hp), fun n' hn' c hc => (h00 _).trans (hC.sl n' hn' c hc),
      fun w hw => (h00 _).trans ((hC.tb w hw).trans (tT_succ_of (sbit_zero hz hw)).symm),
      fun a ha => (h00 _).trans (hC.row a ha)⟩))
    rw [reg_of hm1 a0]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hC.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
  · -- a zero slice, the last: the table copied
    have hz : slice (rnB m t b) n 0 ||| slice (rnB m t b) n 1 = 0 := by
      have h := hc1.2.1
      simp only [SBool.eval, CmpOp.apply, low_W64, hor, hl0, beq_iff_eq] at h
      exact h
    have h63 : n = 63 := by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq, hadd, hl1024] at h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega_only [this, hn]
    subst h63
    have hk1 := hm1.kept hwf
    have hf1 := walkW hpre hm1 hwf ww1 (by decide) (by decide)
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 sp1).trans (eval_ptr rfl 24)
    have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
      rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
    have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1728 :=
      (reg_of hm1 di1).trans ((eval_ptr rfl 1760).trans (f_g m 1728))
    have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 3744 :=
      (reg_of hm1 si1).trans ((eval_ptr rfl 3776).trans (f_g m 3744))
    have hlen : Memcpy.len st1.data = 1024 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [reg_of hm1 dx1]; rfl
    have hdf1 : st1.data.df = false := hm1.df.trans (hF.bd.cf.df.trans hpre.df)
    obtain ⟨sM, sN, sd, sz⟩ := mc_src hpre (hk.trans hk1) (o := 1728) (a := 3744) (n := 1024) (by decide)
      (by decide) hsrc (.inl (by decide)) hsp1n
    have hP1 := mc_pre hpre (hk.trans hk1) (by decide) hdst hlen hsp1n hdf1 sM sN sd sz
    refine call_leafWX hpc1 hmc hP1 (mcWin hpre (o := 1728) (n := 1024) (by decide) hsp1n hdst hlen) fun st2
        hpc2 hsp2 hQ => ?_
    obtain ⟨hby, -, hf2, hsv2⟩ := hQ
    have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(1728, 1728 + 1024)]) :=
      hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
    have hf : SameOutside st.data.dmem st2.data.dmem (InWin m ([(0, 0)] ++ [(1728, 1728 + 1024)])) := win_app hf1 hf2'
    have hr : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => by
        have hcq : calleeSaved q = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
        rw [hsv2.1 q hcq]; exact reg_all hm1 kp1 hq
    refine .done _ (.inr (.inr ⟨hpc2, fb_win hpre hF hf (by decide) (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df)
      ((rsp_back hsp1 hsp2).trans (f32 m)) ((hr .rbp (.head _)).trans hF.bd.rbp)
      ((hr .r15 (by simp)).trans hF.bd.r15), hC.lt, (hr .r12 (by simp)).trans hC.r12,
      (hr .r14 (by simp)).trans hC.r14, (hr .r13 (by simp)).trans hC.r13,
      ws_win hpre hf hC.wr [96, 224, 256, 416, 128] rfl (by decide), fun w hw => ?_, row_win hpre hF hf hC.row⟩))
    have hdM : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := hP1.dMap.of_kept hsv2.2.1
    have ht := (fwd_winP hpre hf1 (o := 3744 + 8 * w) (by omega_only [hw]) fun w' hw' => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'; exact .inr (by omega_only [])).trans (hC.tb w hw)
    unfold fwd at ht ⊢
    rw [← add_off, ← hdst, word_of_bytesOf hby hP1.sMap hdM (by rw [hlen]; omega_only [hw]), hsrc, add_off, ht,
      sHat_eq, tT_succ_of (sbit_zero hz hw)]
  · -- a nonzero slice
    have hnz : slice (rnB m t b) n 0 ||| slice (rnB m t b) n 1 ≠ 0 := by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64, hor, hl0, beq_eq_false_iff_ne] at h
      exact h
    have hne : slice (rnB m t b) n 0 ≠ 0 ∨ slice (rnB m t b) n 1 ≠ 0 := by
      by_cases h0 : slice (rnB m t b) n 0 = 0
      · exact .inr fun h1 => hnz (by rw [h0, h1]; rfl)
      · exact .inl h0
    have hk1 := hm1.kept hwf
    have h00 := walk0 hm1 hwf ww2
    have hf0 := walkW hpre hm1 hwf ww2 (by decide) (by decide)
    refine .done _ (.inl ⟨_, _, hpc1, fb_win hpre hF hf0 (by decide) hk1 hm1.df
      ((reg_of hm1 sp2).trans ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 kp2 (by simp)).trans hF.bd.rbp)
      ((reg_all hm1 kp2 (by simp)).trans hF.bd.r15), hC.lt, hn, hne,
      fun w hw hx => by rw [xbit_slice hw] at hx; exact hx, (reg_all hm1 kp2 (by simp)).trans hC.rax,
      (reg_all hm1 kp2 (by simp)).trans hC.rcx, (reg_of hm1 dx2).trans hx0, (reg_of hm1 si2).trans hx1, ?_,
      (reg_all hm1 kp2 (by simp)).trans hC.r10, (reg_all hm1 kp2 (by simp)).trans hC.r12,
      (reg_all hm1 kp2 (by simp)).trans hC.r13, (reg_all hm1 kp2 (by simp)).trans hC.r14,
      fun p hp => (h00 _).trans (hC.wr p hp), fun n' hn' c hc => (h00 _).trans (hC.sl n' hn' c hc),
      fun w hw => (h00 _).trans ((hC.tb w hw).trans (tX_self hw).symm),
      fun a ha => (h00 _).trans (hC.row a ha)⟩)
    rw [reg_of hm1 di2]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .r10) (st.data.regs.get64 .rax) = _
    rw [hC.r10, hC.rax]
    exact shl1 n hn

end

end X86.Pilot.NC35FinRing775

end
