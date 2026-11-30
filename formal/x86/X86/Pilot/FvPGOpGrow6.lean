module

public import X86.Pilot.FvPGOpGrow5

/-!
# `leanvm_fv_prove`'s guest: an instruction's push room (92 to 119)

`from107`: `w107` restores the fields (`regs107`), RBP the new buffer: `A119`. `opGrow`: from `A92`, the vector not
full (`noGrow`) or `grow_one` (`gFacts`, `afterGrow`) then `from107`.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **The restores** (107 to 119). -/
theorem from107 (hp : Placed code k) (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)}
    {rest : List UInt8} {st : MachineState} (hG : G107 k K m i hd ops rest st) {R : MachineState → Prop}
    (cont : ∀ st', A119 k K m i hd ops rest st' → Eventually stepX R st') : Eventually stepX R st := by
  have hB := hG.bd
  have hk := hB.kept
  have hwf := E_wf hpre hk 0
  have hm := E_match hB.rsp 0
  ok_split f107 with sp mm rg kp bp bx cx dx si di r8 r9 r10 r11 r14 r15
  refine walk_then hp w107 hwf (by walk_ret) hG.pc hm ⟨fun st3 hh => ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hh
  have hd3 : st3.data.dmem = st.data.dmem := hm3.dmem_eq hwf mm
  have hsp3 : rspOf st3.data = G m := (hm3.regs .rsp _ sp).trans ((E_base _ _ _ 16).trans (by bv_omega))
  refine cont st3 ⟨hpc3, body_same hB st3.pc hd3 hsp3 hm3.df, hG.ls.dmem hd3, by rw [hd3]; exact hG.lt, ?_,
    (keepR_reg hm3 kp (.head _)).trans hG.r12, (keepR_reg hm3 kp (.tail _ (.head _))).trans hG.r13, hG.len, hG.ok,
    by rw [hd3]; exact hG.rd, regs107 hpre hk hG.sl hm3⟩
  rw [show reg st3.data .rbp = _ from hm3.regs .rbp _ bp, show (Sym.load 0 504 8).eval (E m st.data 0) = _ from
    E_load hpre hk 0 (o := 488) (by decide), hd3]
  unfold ptrAt
  rw [FvPNode.fa_add]

/-- **An instruction's push room** (92 to 119). -/
theorem opGrow (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat}
    {ops : List (List Nat)} {rest : List UInt8} {st : MachineState} (hA : A92 k K m i hd ops rest st)
    {R : MachineState → Prop} (cont : ∀ st', A119 k K m i hd ops rest st' → Eventually stepX R st') :
    Eventually stepX R st := by
  have hB := hA.bd
  have hk := hB.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 107)).toBitVec
  have hm := E_match hB.rsp (Host.addrOf (k + 107)).toBitVec
  ok_split f92 with s0sp s0m s0rg s0k s1sp s1rg s1di s1k s1bx s1bp s1r14 s1r15 s1ww l40 l32 l56 l96 l112 l80 l72
  refine walk_then hp w92 hwf (by walk_ret) hA.pc hm ⟨fun st1 hh => cont st1 (noGrow hpre hA hh.1 hh.2.2 hh.2.1.1),
    fun st1 hh => ?_, trivial⟩
  obtain ⟨hm1, hcd, hpc1⟩ := hh
  have hc0 : fullS.eval (E m st.data (Host.addrOf (k + 107)).toBitVec) = false := hcd.1
  rw [fullS_eval, Bool.not_eq_false', beq_iff_eq] at hc0
  have hfull : reg st.data .r13 = word st.data.dmem (fa m 480) :=
    hc0.trans (E_load hpre hk _ (o := 480) (by decide))
  have hs01 : SameOutside st.data.dmem st1.data.dmem (FW m lim92) := fw_of hm1 hwf s1ww rfl (by decide) rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ s1sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hdi1 : reg st1.data .rdi = fa m 480 := (hm1.regs .rdi _ s1di).trans ((E_base _ _ _ 496).trans (fa_ptr m 480))
  have hls1 := LS.keep hpre hA.ls hs01 (by decide) hk1
  obtain ⟨hli, hi⟩ := len_i hls1
  have hc01 := fw_word hpre hs01 (ps := prot) (by decide) (r := (496, 520)) (by simp [prot]) (o := 480) (by decide)
    (by decide) (by decide)
  have hfull1 : lenAt st1.data.dmem (fa m 480) = capAt st1.data.dmem (fa m 480) := by
    rw [hli]
    unfold capAt
    rw [hc01, ← hfull, hA.r13, BitVec.toNat_ofNat]
    omega
  obtain ⟨hfit, hsp, hal, hwM, hwN, hwG, hvM, hvN, hvG, hvW, hbW⟩ := gFacts hpre hls1 (hk.trans hk1) hsp1 hfull1
  have pre := growPre hdi1 hls1.ops.vec hfit hsp hal hwM hwN hwG hvM hvN hvG hvW hbW
    (by rw [hm1.df]; exact hB.df.trans hpre.stk.df)
  exact call_leaf hpc1 hc.gOp pre fun st2 hpc2 hsp2 hpost => from107 hp hpre
    (afterGrow hpre hA hs01 hk1 hsp1 hdi1 hm1.df (keepR_reg hm1 s1k (.head _))
      (keepR_reg hm1 s1k (.tail _ (.head _))) (slots_of hpre hk hA.regs hm1) hfull hpc2 hsp2 hpost) cont

end

end

end X86.Pilot.FvPG
