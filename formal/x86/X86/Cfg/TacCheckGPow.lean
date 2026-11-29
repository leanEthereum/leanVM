module

public import X86.Pilot.GPowersTask
public import X86.Cfg.Tac

/-! `GPowersTask.callStep` again, by the step tactics (a validation of `X86.Cfg.Tac`). -/

namespace X86.Cfg.TacCheckGPow

open X86.Sym X86.Code.F.New_call_40 X86.Pilot X86.Pilot.GPowersTask

@[expose] public section

variable [Host]

theorem callStep {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : Head k m i st) :
    Eventually (step1 Host.exe) (After k m i) st := by
  pre_facts hpre
  have hfn := f_nat hpre
  have hlt := hH.lt
  have hkm : Mapped st.data.dmem (F m) 160 := hpre.kMap.of_kept hH.cf.kept
  let E := Env.ofMachine st.data [(F m, 160)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SL st.data := by match_auto using [SL] [hH.rsp]
  ok_split wL_ok with hdi hsp hr12 hbx h14 h15 hk2 hww hr
  walk_leaves hp wL hwf hH.pc hm []
  have hcf1 : CallFrame m (F m) (ws m) st'.data := by cf_walk hH.cf hm' hwf hww
  have hfr1 : SameOutside m.dmem st'.data.dmem (Xr m (8 * (i - sOf m))) := by
    frame_auto [hH.frame, frR hm' hwf hww (r := 0) rfl rfl] using [Xr]
  have hsp1 : rspOf st'.data = F m + BitVec.ofNat 64 104 := by reg_auto []
  have hFd : GPow.F st'.data = F m := by unfold GPow.F; rw [hsp1]; exact BitVec.add_sub_cancel _ _
  have hn : 8 * (i - sOf m) ≤ 8 * (eOf m - sOf m) := by omega
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (F m) 104 (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    simpa only [BitVec.add_zero] using words_off (ws := ws m) (lo := 0) (n := 104) hpre.kNw rfl (by decide)
  have hi : i < 2 ^ 64 := by have : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt; omega
  refine CallFrame.step (env := E) hcf1 hpc' hg (gpre hpre hsp1 hcf1.kept hn hfr1) (X := InRange (F m) 104)
    (fun d' hq => ⟨hFd ▸ hq.2.1, hq.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hf2, -⟩ := hq
  rw [hFd] at hf2
  obtain ⟨t1, t2⟩ := tbl hpre hn hfr1
  have he : GPow.eOf st'.data = i % 2 ^ 32 := by
    unfold GPow.eOf
    rw [reg_of hm' hdi]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r14)).toNat % 2 ^ 32 = _
    rw [trunc_mod, hH.r14, lt64 hi]
  have hst2 : SameOutside st.data.dmem st2.data.dmem (InRange (F m) 152) :=
    by frame_auto [frR hm' hwf hww (r := 0) rfl rfl, hf2]
  refine ⟨hpc2, hH.ge, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf2, fun t h1 h2 => ?_, ?_⟩
  · rw [hax, gpowM_eq, he]
    exact gpowE_congr t1 t2 (Nat.mod_lt _ (by decide))
  · rw [hcs2 _ rfl]; reg_auto [hH.rbx]
  · rw [hcs2 _ rfl]; reg_auto [hH.r14]
  · rw [hcs2 _ rfl]; reg_auto [hH.r14]
  · rw [hcs2 _ rfl]; reg_auto [hH.r15]
  · rw [hcs2 _ rfl]; reg_auto [hH.rbp]
  · rw [hcs2 _ rfl]; reg_auto [hH.r13]
  · rw [rsp_back hsp1 hsp2]
  · rw [hst2.word fun j hj => slot_notF hpre h1 (by omega) hj]
    exact hH.done t h1 h2
  · frame_auto [hfr1, hf2] using [Xr]

end

end X86.Cfg.TacCheckGPow
