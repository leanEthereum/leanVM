module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRingTT
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnRingTWF
import all X86.Pilot.NC35TurnRingTW6

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRingTT`

`step562`, `step568` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRingTT

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnRingTDefs X86.Pilot.NC35TurnRingTWF
open X86.Pilot.NC35TurnRingTW6 X86.Pilot.NC35TurnRingTFD
open X86.Pilot.NC35FinRingKit (InWin walkW win_app call_win win_stk win_fr fwd_winP mc_pre mc_src)
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The fold to frame 3744** (562 to 568). -/
theorem step562W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre
    Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState)
    (hL : L562 k m t h d0 A b st) : Eventually (wstepX Alloc.Reg (Wt m)) (R568 k m t h d0 A b) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hL.rg
  have hB := hG.fx.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 568)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S562 st.data := by match_with using [S562] [hrsp] [hal]
  ok_split w562_ok with adi asi adx a12 a14 asp akp aww arg
  walk_openWX hp w562 hwf (allWithin_box w562 w562_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hL.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := walkW hpre hm1 hwf aww rfl (by decide)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
    rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
  have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 3744 :=
    (reg_of hm1 adi).trans ((eval_ptr rfl 3776).trans (f_g m 3744))
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 1696 :=
    (reg_of hm1 asi).trans ((eval_ptr rfl 1728).trans (f_g m 1696))
  have hlen : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 adx]; rfl
  have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
  obtain ⟨sM, sN, sA, sZ⟩ := mc_src hpre (hk.trans hk1) (o := 3744) (a := 1696) (n := 1024) (by decide) (by decide)
    hsrc (.inr (by decide)) hsp1n
  have hP1 := mc_pre hpre (hk.trans hk1) (o := 3744) (n := 1024) (by decide) hdst hlen hsp1n hdf1 sM sN sA sZ
  refine call_leafWX hpc1 hmc hP1 (mcWin hpre (o := 3744) (n := 1024) (by decide) hsp1n hdst hlen) fun st2
      hpc2 hsp2 hQ => ?_
  obtain ⟨hby, -, hf2, hsv2⟩ := hQ
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(3744, 3744 + 1024)]) :=
    hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
  have hsp2' : rspOf st2.data = G m := (rsp_back hsp1 hsp2).trans (f32 m)
  have hf := win_app hf1 hf2'
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hcq : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    rw [hsv2.1 q hcq]; exact reg_all hm1 akp hq
  refine .done _ ⟨hpc2, rg_win hpre hG hf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df) hsp2' ((hr .rbp (by simp)).trans hB.rbp)
    ((hr .r15 (by simp)).trans hB.r15) (hr .rbx (by simp)), (hr .r13 (by simp)).trans hL.r13,
    (hsv2.1 .r14 rfl).trans ((reg_of hm1 a14).trans ((eval_ptr rfl 3776).trans (f_g m 3744))),
    (hsv2.1 .r12 rfl).trans ((reg_of hm1 a12).trans ((eval_ptr rfl 1728).trans (f_g m 1696))), hL.nz, hL.untag,
    ps_stk hpre hB.k0 hB.heap hf (fun q h => win_stk hpre h) hL.ps, fun i hi => ?_⟩
  have hdM : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := hP1.dMap.of_kept hsv2.2.1
  have hd := hL.done (i / 2) (by omega_only [hi]) (i % 2) (Nat.mod_lt _ (by decide))
  rw [show 1696 + 16 * (i / 2) + 8 * (i % 2) = 1696 + 8 * i by omega, show 2 * (i / 2) + i % 2 = i by omega] at hd
  rw [← hd, ← fwd_winP hpre hf1 (o := 1696 + 8 * i) (by omega_only [hi]) (fun w hw => by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; exact .inr (by omega_only []))]
  unfold fwd
  rw [← add_off, ← hdst, word_of_bytesOf hby hP1.sMap hdM (by rw [hlen]; omega_only [hi]), hsrc, add_off]

/-- **The fold to frame 1727** (568 to 572). -/
theorem step568W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre
    Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState)
    (hR : R568 k m t h d0 A b st) : Eventually (wstepX Alloc.Reg (Wt m)) (R572 k m t h d0 A b) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hB := hG.fx.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 572)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have h14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 3776 := hR.r14.trans (f_g m 3744).symm
  have hm : Match E S568 st.data := by match_with using [S568] [hrsp, h14] [hal]
  ok_split w568_ok with adi asi adx asp akp aww arg
  walk_openWX hp w568 hwf (allWithin_box w568 w568_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hR.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := walkW hpre hm1 hwf aww rfl (by decide)
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have hsp1n : (rspOf st1.data).toNat + 8 = (G m).toNat := by
    rw [hsp1, f_add hpre (by decide)]; omega_only [f0, g3]
  have hdst : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1727 :=
    (reg_of hm1 adi).trans ((eval_ptr rfl 1759).trans (f_g m 1727))
  have hsrc : Memcpy.src st1.data = G m + BitVec.ofNat 64 3744 :=
    (reg_of hm1 asi).trans ((eval_ptr rfl 3776).trans (f_g m 3744))
  have hlen : Memcpy.len st1.data = 1024 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 adx]; rfl
  have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
  obtain ⟨sM, sN, sA, sZ⟩ := mc_src hpre (hk.trans hk1) (o := 1727) (a := 3744) (n := 1024) (by decide) (by decide)
    hsrc (.inl (by decide)) hsp1n
  have hP1 := mc_pre hpre (hk.trans hk1) (o := 1727) (n := 1024) (by decide) hdst hlen hsp1n hdf1 sM sN sA sZ
  refine call_leafWX hpc1 hmc hP1 (mcWin hpre (o := 1727) (n := 1024) (by decide) hsp1n hdst hlen) fun st2
      hpc2 hsp2 hQ => ?_
  obtain ⟨hby, -, hf2, hsv2⟩ := hQ
  have hf2' : SameOutside st1.data.dmem st2.data.dmem (InWin m [(1727, 1727 + 1024)]) :=
    hf2.mono fun q h => call_win hpre (by decide) hsp1n q (by rw [hdst, hlen] at h; exact h)
  have hsp2' : rspOf st2.data = G m := (rsp_back hsp1 hsp2).trans (f32 m)
  have hf := win_app hf1 hf2'
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => by
      have hcq : calleeSaved q = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hsv2.1 q hcq]; exact reg_all hm1 akp hq
  refine .done _ ⟨hpc2, rg_win hpre hG hf (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (hk1.trans hsv2.2.1) (hsv2.2.2.trans hm1.df) hsp2' ((hr .rbp (by simp)).trans hB.rbp)
    ((hr .r15 (by simp)).trans hB.r15) (hr .rbx (by simp)), (hr .r13 (by simp)).trans hR.r13,
    (hr .r12 (by simp)).trans hR.r12, hR.nz, hR.untag,
    ps_stk hpre hB.k0 hB.heap hf (fun q h => win_stk hpre h) hR.ps, fun i hi => ?_⟩
  have hdM : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := hP1.dMap.of_kept hsv2.2.1
  rw [← hR.fold i hi, ← fwd_winP hpre hf1 (o := 3744 + 8 * i) (by omega_only [hi]) (fun w hw => by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; exact .inr (by omega_only []))]
  unfold fwd
  rw [← add_off, ← hdst, word_of_bytesOf hby hP1.sMap hdM (by rw [hlen]; omega_only [hi]), hsrc, add_off]

end

end X86.Pilot.NC35TurnRingTT

end
