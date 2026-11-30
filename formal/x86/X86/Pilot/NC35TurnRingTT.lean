module

public import X86.Pilot.NC35TurnRingTFD
public import X86.Pilot.NC35TurnRingTW6
import all X86.Pilot.NC35TurnRingTWF
import all X86.Pilot.NC35TurnRingTW6

/-!
# `Terms::project`'s pool task (`New_call_35`): the fold copied

`FdR` and `Rg` through a change of frame windows (`fdR_stk`, `rg_win`). Past the fold (562, `L562`):
`memcpy(G + 3744, G + 1696, 1024)` (`step562`); then `memcpy(G + 1727, G + 3744, 1024)` (`step568`).
-/

namespace X86.Pilot.NC35TurnRingTT

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnRingTDefs X86.Pilot.NC35TurnRingTWF
open X86.Pilot.NC35TurnRingTW6 X86.Pilot.NC35TurnRingTFD
open X86.Pilot.NC35FinRingKit (InWin walkW win_app call_win win_stk win_fr fwd_winP mc_pre mc_src)

@[expose] public section

variable [AllocModel] [XHost]

/-- **`FdR` through a change** of the stack below the saves, missing the constants', the table's and `Fd`'s words. -/
theorem fdR_stk {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {st st' : MachineState}
    (hF : FdR m t h d0 A st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (lim : List (Nat × Nat))
    (hw : ∀ q, X q → (∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) (hd : winOk lim = true) (hd' : fdOk lim = true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) : FdR m t h d0 A st' := by
  obtain ⟨w44, w168, w592, w1184⟩ := fdOk_win hd'
  refine ⟨bd_stk hpre hF.bd hf hX lim hw hd hk hdf hsp hbp h15, hF.lo, hF.hi,
    (fwd_win hpre hf hw w592 (by decide) (Nat.le_refl _) (by omega_only [])).trans hF.w592, ?_,
    (fwd_win hpre hf hw w168 (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hF.w168,
    fun x hx => (fwd_win hpre hf hw w1184 (by decide) (by omega_only []) (by omega_only [hx])).trans (hF.wd x hx),
    fun x hx => (fwd_win hpre hf hw w592 (by decide) (by omega_only []) (by omega_only [hx])).trans (hF.wl x hx)⟩
  rw [fbyte_keep hpre hf (o := 44) (by decide) fun q hq => ?_]
  · exact hF.b44
  rcases hw q hq with ⟨w, hwl, a, b⟩ | a | a
  · rcases w44 w hwl with c | c
    · exact .inl (by omega_only [b, c])
    · exact .inr (by omega_only [a, c])
  · exact .inl (by omega_only [a])
  · exact .inr (by omega_only [a])

/-- **`Rg` through a change of frame windows** missing its words (decided). -/
theorem rg_win {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat}
    {st st' : MachineState} (hG : Rg m t h d0 A b st) {lim : List (Nat × Nat)}
    (hf : SameOutside st.data.dmem st'.data.dmem (InWin m lim)) (hd : winOk lim = true) (hd' : fdOk lim = true)
    (hav : ([96, 128, 176] : List Nat).all (fun o => lim.all fun w => decide (o + 8 ≤ w.1) || decide (w.2 ≤ o)) =
      true)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hsp : rspOf st'.data = G m)
    (hbp : st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (h15 : st'.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544)
    (hbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx) : Rg m t h d0 A b st' := by
  have hv : ∀ o ∈ ([96, 128, 176] : List Nat), ∀ w ∈ lim, o + 8 ≤ w.1 ∨ w.2 ≤ o := fun o ho w hw => by
    have := List.all_eq_true.mp (List.all_eq_true.mp hav o ho) w hw
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using this
  exact ⟨fdR_stk hpre hG.fx hf (fun q h => win_stk hpre h) lim (fun q h => win_fr h) hd hd' hk hdf hsp hbp h15,
    hG.lt, hbx.trans hG.rbx, (fwd_winP hpre hf (o := 96) (by decide) (hv 96 (.head _))).trans hG.w96,
    (fwd_winP hpre hf (o := 128) (by decide) (hv 128 (.tail _ (.head _)))).trans hG.w128,
    (fwd_winP hpre hf (o := 176) (by decide) (hv 176 (.tail _ (.tail _ (.head _))))).trans hG.w176⟩

/-- **The fold to frame 3744** (562 to 568). -/
theorem step562 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState)
    (hL : L562 k m t h d0 A b st) : Eventually (stepX) (R568 k m t h d0 A b) st := by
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
  walk_open hp w562 hwf hL.pc hm [] [] as st1 hm1 hc1 hpc1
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
  refine call_leaf hpc1 hmc hP1 fun st2 hpc2 hsp2 hQ => ?_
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
theorem step568 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState)
    (hR : R568 k m t h d0 A b st) : Eventually (stepX) (R572 k m t h d0 A b) st := by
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
  walk_open hp w568 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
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
  refine call_leaf hpc1 hmc hP1 fun st2 hpc2 hsp2 hQ => ?_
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
