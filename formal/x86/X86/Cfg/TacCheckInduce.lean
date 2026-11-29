module

public import X86.Pilot.InduceBasisSteps
public import X86.Cfg.Tac

/-! `InduceBasisTask.chead` again, by the step tactics (a validation of `X86.Cfg.Tac`). -/

namespace X86.Cfg.TacCheckInduce

open X86.Sym X86.Model X86.Code.F.New_call_25 X86.Pilot.InduceBasisTask

@[expose] public section

variable [Host]

theorem chead {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState)
    (hC : C61 k m i kk st) : Eventually (step1 Host.exe) (fun st => E144 k m i kk st ∨ H85 k m i kk 0 st) st := by
  have hlt := hC.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hC.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk : Kept m.dmem st.data.dmem := hC.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  pre_facts hpre
  have kH := hpre.kH
  rw [Apart] at kH
  have hmH := hpre.hMap.of_kept hk
  let E := Env.ofMachine st.data [(G m, 896), (tbQ m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SC0 st.data := by match_auto using [SC0] [hC.rsp, hC.rbx]
  have hh : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (tbQ m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl hmH ho).trans (keepRd hpre (by omega) hf0 hpre.bH.symm hpre.kH.symm hpre.hNw ho)
  have hL : (E.load 1 16 8).toNat = tN m := by rw [hh 16 (by decide)]; rfl
  walk_leaves hp wC0 hwf hC.pc hm [hL]
  · ok_split wC0_0 with hok hsp h14 hbp hzr hww hrg
    have htn : tN m = 0 := by leaf_nat hc [hL]
    obtain ⟨hcw, hfx, hcs, htk⟩ := c_after hpre hC rfl hwf hm' (by rw [hrg]; rfl) hok hww hbp
    refine .done _ (.inl ⟨hpc', hC.lt, by reg_auto [hC.r14], by reg_auto [], hcw, fun q hq => ?_, hfx, hcs, htk⟩)
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hzr q (List.mem_range.mpr hq))), htn]
    exact zR_val E m i kk q
  · ok_split wC0_1 with hok hsp h14 hbp hzr h13 h15 hbx h12 hww hrg
    have htn : 0 < tN m := by leaf_nat hc [hL]
    obtain ⟨hcw, hfx, hcs, htk⟩ := c_after hpre hC rfl hwf hm' (by rw [hrg]; rfl) hok hww hbp
    refine .done _ (.inr ⟨hpc', htn, hC.lt, by rw [reg_of hm' h12, r12C_eval (hh 16 (by decide))]; rfl,
      by rw [reg_of hm' h13]; rfl, (reg_of hm' h15).trans (hh 8 (by decide)),
      by reg_auto [hC.rcx, mulN, Nat.mul_comm], by reg_auto [hC.r14], by reg_auto [], hcw, fun q hq => ?_, hfx, hcs,
      htk⟩)
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hzr q (List.mem_range.mpr hq)))]
    exact zR_val E m i kk q

end

end X86.Cfg.TacCheckInduce
