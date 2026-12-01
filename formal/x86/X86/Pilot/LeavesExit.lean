module

public import X86.Pilot.LeavesGeo
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: the exit

The pops and the return (`wX`), from `EX`.
-/

namespace X86.Pilot.LeavesExit

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo

@[expose] public section

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) && wX.S0.reg .rbx == some (.load 0 0 8) &&
    wX.S0.reg .r12 == some (.load 0 8 8) && wX.S0.reg .r13 == some (.load 0 16 8) &&
    wX.S0.reg .r14 == some (.load 0 24 8) && wX.S0.reg .r15 == some (.load 0 32 8) &&
    wX.S0.reg .rbp == some (.load 0 40 8) && wX.S0.mem == []) = true := by decide +kernel

variable [XHostV]

omit [XHostV] in
theorem sa_add (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- The pushes and the return address: 56 bytes from `SA`, part of the stack. -/
theorem sa_part {m : MachineData} (hpre : Pre m) : Mapped m.dmem (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw (Kept.refl _) (by omega) (by omega)

/-- **The exit**: the pops and the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (stepX) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := sa_part hpre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hcf := hX.cf
  have hmS' : Mapped st.data.dmem (SA m) 56 := hmS.of_kept hcf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS', hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hbx h12 h13 h14 h15 hbp hmem
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hok : popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] = true := by
    simp [popsOk, popOf, hbx, h12, h13, h14, h15, hbp]
  have hw : ∀ o v, (o, v) ∈ ws m → word st.data.dmem (SA m + BitVec.ofNat 64 o) = v := fun o v h => hcf.word_at h
  refine ⟨exit_ret (r := 0) rfl hmS' (by decide) (hw 48 _ (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩
  · rw [hd]
    exact hX.res
  · rw [hd]
    exact hX.fr
  · refine ⟨exit_saved hm' rfl hmS' hok (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by simpa using hw 0 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 8 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 16 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 24 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 32 _ (by simp [ws])⟩
      · exact ⟨by decide, hw 40 _ (by simp [ws])⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hn (by simp)

end

end X86.Pilot.LeavesExit
