module

public import X86.Pilot.ExpandInv
public import X86.Spec.Kit
public import X86.Spec.EnvKit

/-!
# `constraints::expand`'s pool task (`New_call_23`): the steps

Each step runs one of `ExpandWalks`' walks from one of `ExpandInv`'s invariants to the next. This file holds the exit; the other steps are in `ExpandCalls2` to `ExpandMul`.
-/

namespace X86.Pilot.ExpandTask

open X86.Sym X86.Code.F.New_call_50580ca7 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv

@[expose] public section

section
variable [XHostV]

theorem sa_nat {m : MachineData} (hpre : Pre m) : (SA m).toNat = (rspOf m).toNat - 48 := by
  have h := hpre.kLo
  unfold SA
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem sa_add (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- The pushes and the return address: 56 bytes from `SA`, part of the stack the precondition maps. -/
theorem sa_part {m : MachineData} (hpre : Pre m) : Mapped m.dmem (SA m) 56 ∧ NoWrap (SA m) 56 := by
  have k0 := hpre.kNw
  have hk := hpre.kLo
  unfold NoWrap at k0
  have hT : SA m = T m + BitVec.ofNat 64 928 := by
    unfold SA T
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hT]
  exact ⟨hpre.kMap.shift (by decide), hpre.kNw.shift (by decide) (by decide)⟩

/-- **The exit**: the pops and the return. -/
theorem exitStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : EX k m st) : Eventually (stepX) (Ret m) st := by
  obtain ⟨hmS, hnS⟩ := sa_part hpre
  have hmS' : Mapped st.data.dmem (SA m) 56 := hmS.of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS', hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hbx h12 h13 h14 h15 hbp hmem
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hok : popsOk wX.S0 0 [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)] = true := by
    simp [popsOk, popOf, hbx, h12, h13, h14, h15, hbp]
  refine ⟨exit_ret (r := 0) rfl hmS' (by decide) hX.fix.ret hpc',
    exit_rsp hm' rfl hsp (by rw [← sa_add m, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩
  · rw [hd]
    exact hX.done
  · rw [hd]
    exact hX.frame
  · refine ⟨exit_saved hm' rfl hmS' hok (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by simpa using hX.fix.sv 0 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 1 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 2 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 3 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 4 (by decide)⟩
      · exact ⟨by decide, hX.fix.sv 5 (by decide)⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hn (by simp)

end

end

end X86.Pilot.ExpandTask
