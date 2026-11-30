module

public import X86.Pilot.NodeAggStepLists4
public import X86.Pilot.NodeAggWalks
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: from 141 to `claim_lists`' return

Walk `w141` (the arguments, the return slot) to the call (`AtCall`), `claim_lists`' contract (`clPre`), back at 146
(`keep146`, `new146`, the callee-saved registers).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **From 141 to `claim_lists`' return** (146). -/
theorem toCall (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {i : Nat} {st : MachineState}
    (hA : At k K m 141 (ILists m i) st) :
    Eventually stepX (At146 k K m i (word st.data.dmem (fa m 392))) st := by
  obtain ⟨-, hi, LS, L1⟩ := hA.inv
  rw [nC_eq] at hi
  obtain ⟨h13, hbx, h14, h15, hbp, h12, hws, hne, hda, hblk⟩ := L1
  generalize hLd : word st.data.dmem (fa m 392) = B at LS h13 hblk ⊢
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  let E := Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 146)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hrbp : st.data.regs.get64 .rbp = R0 m + BitVec.ofNat 64 736 := hbp.trans (r0_fa m 704).symm
  have hm : Match E S141 st.data := by match_with using [S141] [hrsp, hrbp] [hr, hal, h1, h2]
  ok_split w141_ok with k0 si0 di0 bp0 sp0 ra0 ww0 rg0
  walk_open hp w141 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hws' : WordsAt st.data.dmem (G m) (ws141 m B) := by
    intro p hp'
    simp only [ws141, List.mem_cons] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | hp'
    · exact hws _ (by simp)
    · exact hws _ (by simp)
    · exact hws _ (by simp)
    · exact hws _ (by simp)
    · exact hLd
    · exact hws _ (by simp)
    · exact hws p (by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr hp')))))
  have hAC : AtCall K m i B st st1.data :=
    { bd := hB, lt := hi, f1 := frR hm1 hwf ww0 (r := 0) rfl (by decide), k1 := hm1.kept hwf
      sp := (reg_of hm1 sp0).trans (eval_ptr rfl 24)
      rdi := (reg_of hm1 di0).trans ((eval_ptr rfl 736).trans (r0_fa m 704))
      rsi := (reg_of hm1 si0).trans h15
      df := hm1.df
      r13 := (reg_all hm1 k0 (q := .r13) (by simp)).trans h13
      rbx := (reg_all hm1 k0 (q := .rbx) (by simp)).trans hbx
      r14 := (reg_all hm1 k0 (q := .r14) (by simp)).trans h14
      r15 := (reg_all hm1 k0 (q := .r15) (by simp)).trans h15
      rbp := (reg_of hm1 bp0).trans ((eval_ptr rfl 736).trans (r0_fa m 704))
      r12 := (reg_all hm1 k0 (q := .r12) (by simp)).trans h12
      ws := hws', ne := hne, da := hda, blk := hblk, ls := LS }
  refine call_leaf hpc1 hc.clists (clPre hc hpre hAC) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨kb, kws, kne, kda, kblk, kls⟩ := keep146 hc hpre hAC hq hsp2 st2.pc
  have hcs := hq.2.2.2.2.2.2.2.2.2.1
  exact ⟨hpc2, kb, hi, (hcs .r13 rfl).trans hAC.r13, (hcs .rbx rfl).trans hAC.rbx, (hcs .r14 rfl).trans hAC.r14,
    (hcs .r15 rfl).trans hAC.r15, (hcs .rbp rfl).trans hAC.rbp, (hcs .r12 rfl).trans hAC.r12, kws, kne, kda, kblk,
    kls, new146 hc hpre hAC hq⟩

end

end X86.Pilot.NodeAggStepLists
