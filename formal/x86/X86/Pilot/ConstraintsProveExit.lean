module

public import X86.Pilot.ConstraintsProveCall
import all X86.Pilot.ConstraintsProveWalksG
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the exit (834 to the return)

Walk `w834`: RSP from RBP, the six saves popped, the return. From a state keeping what every cut keeps (`Body`) whose
transcript is a run of the model ending in the claims at the slot, the contract's goal (`Done`).
-/

namespace X86.Pilot.ConstraintsProveExit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveWalksG X86.Code.F.Constraints_prove

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem sa_add (m : MachineData) (o : Nat) (h : (rspOf m).toNat + 8 ≤ 2 ^ 64) (h48 : 48 ≤ (rspOf m).toNat)
    (ho : o < 56) : (SA m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 48 + o := by
  have hs : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below h48
  rw [toNat_add_ofNat _ _ (by omega), hs]

/-- **The exit** (834 to the return): the saves popped, the contract's goal. -/
theorem exit {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 834)) (hB : Body K m st)
    (hout : ∃ chi evals, Runs (whole m) (s0 m) (chi, evals) (psAt m st.data.dmem) ∧
      OutAt m st.data.dmem (outP m) chi evals) : Eventually stepX (Done K m) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hmS : Mapped st.data.dmem (SA m) 56 := fun i hi => by
    have e := sa_add m i g3 (by omega) (by omega)
    exact (stk_byte hpre hB (q := SA m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩).1
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S834 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split w834_ok with _kp _bx _bp sp _r12 _r13 _r14 _r15 hmem _rg
  refine walk_then hp w834 hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  obtain ⟨chi, evals, hrun, hO⟩ := hout
  refine ⟨exit_ret (r := 0) rfl hmS (o := 48) (by decide) (hB.saves (48, word m.dmem (rspOf m)) (by simp [svWs]))
    hpc', exit_rsp hm' (r := 0) rfl sp (k := 56) ?_, ⟨⟨chi, evals, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · unfold SA
    rw [show BitVec.ofNat 64 56 = 48#64 + 8#64 by decide, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · rw [hd]; exact hrun
  · rw [hd]; exact hO
  · rw [hd]; exact hB.psOk
  · rw [hd]; exact hB.fr
  · refine ⟨exit_saved hm' (r := 0) rfl hmS w834_pops (fun p hp => ?_) (fun q hq hn => ?_), fun q hn hq => ?_,
      hm'.df.trans hB.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hB.saves (0, reg m .rbx) (by simp [svWs])⟩
      · exact ⟨by decide, hB.saves (8, reg m .r12) (by simp [svWs])⟩
      · exact ⟨by decide, hB.saves (16, reg m .r13) (by simp [svWs])⟩
      · exact ⟨by decide, hB.saves (24, reg m .r14) (by simp [svWs])⟩
      · exact ⟨by decide, hB.saves (32, reg m .r15) (by simp [svWs])⟩
      · exact ⟨by decide, hB.saves (40, reg m .rbp) (by simp [svWs])⟩
    · exact (hn (by cases q <;> simp_all [calleeSaved])).elim
    · rw [hd]; exact hB.ko q hn hq

end

end

end X86.Pilot.ConstraintsProveExit
