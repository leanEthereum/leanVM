module

public import NativeRustcVmX64.Bus.AccumulateSide.TPre

/-! # `accumulate_side`: output and return (x86-64) -/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVmX64.Bus (wf1 wordAt_write_eq)
open NativeRustcVm (EWAt WordAt)

@[expose] public section

abbrev totalA (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block)
    (Fm : Array (Array FormW)) (SL : BusLayoutW) (m0 : MachineData) : EW :=
  treeA m0 + knA SL m0 (cA SL m0) + onesT SL (ptA m0) bl.length +
    (stA L rows bl Fm SL m0 bl.length).2

end

/-- The order of the machine's XORs, with the tree read last. -/
private def sumLimb (known : Nat) (pad ones : Reg64) (tree : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (Lw known) (Rg pad)) (Rg ones)) (.load 2 tree 8)

private theorem total_order (k p o t : EW) : k + p + o + t = t + k + o + p := by
  calc
    k + p + o + t = t + (k + (p + o)) := by rw [ew_add_comm (k + p + o) t, ew_add_assoc k p o]
    _ = t + (k + (o + p)) := by rw [ew_add_comm p o]
    _ = t + k + o + p := by simp only [ew_add_assoc]

private def outWord : List (Sym × Nat) := [(Lw 128,5)]

private theorem exit26a : exec b26a treeS = some (after b26a treeS, .fall) := run_b26a
private theorem exit26b : exec b26b outS = some (after b26b outS, .fall) := run_b26b
private theorem exit27 : exec b27 outS = some (after b27 outS, .ret (.load 0 288 8)) := run_b27

private theorem ok26a : MidOk F 8 slots (after b26a treeS) = true ∧
    (after b26a treeS).mem = [] ∧ trackOk [296,80,24] (after b26a treeS) DTableHead outWord = true ∧
    (after b26a treeS).reg .rcx = some (sumLimb 120 .rax .r13 0) ∧
    (after b26a treeS).reg .rsi = some (sumLimb 104 .r9 .rbp 8) ∧
    (after b26a treeS).reg .rdx = some (sumLimb 112 .rsi .rbx 16) := by native_decide

private def StoreWord (S : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ i < 8, findWrite r (o+i) S.mem = some (v,i)
private instance (S : SState) (r o : Nat) (v : Sym) : Decidable (StoreWord S r o v) := by
  unfold StoreWord; infer_instance

private theorem ok26b : MidOk F 8 slots (after b26b outS) = true ∧
    trackOk [296,32] (after b26b outS) outWord outWord = true ∧
    StoreWord (after b26b outS) 1 8 (Rg .rcx) ∧ StoreWord (after b26b outS) 1 16 (Rg .rsi) ∧
    StoreWord (after b26b outS) 1 24 (Rg .rdx) ∧ StoreWord (after b26b outS) 0 56 (.lit 1) := by
  native_decide

private theorem ok27 : EpiOk F slots (after b27 outS) = true ∧
    StoreWord (after b27 outS) 1 0 (Lw 48) ∧
    (∀ w ∈ (after b27 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) := by native_decide

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

/-- Read the tree before writing any result bytes, so it may alias the return slot. -/
theorem finish (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hDone : TableDone h m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ AccumulateSidePost L rows bl Fm SL m0 st.data)
      ⟨m, Host.addrOf (k + b26Offset)⟩ := by
  let args := rspOf m0 + 8#64
  let tr := stackArg m0 9
  let out := reg m0 .rdi
  let ro := [(args,80), (tr,24)]
  let E := envRo m0 m ro 0
  let V := TV h bl.length
  let t := totalA L rows bl Fm SL m0
  have hwf : E.WFRo := wfRo h hDone.st.fr.kept fun p hp ↦ by
    change p ∈ [(args,80),(tr,24)] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h.argsIn.1
    · exact h.tree.1
  have harg : E.load 1 72 8 = tr := St.arg h hDone.st (fun _ hq ↦ hq) (i := 9) (by native_decide)
  have halias : AllOf (fun p ↦ p.1.eval E = E.base p.2.1 + BitVec.ofInt 64 p.2.2)
      (argAliases ++ [(.load 1 72 8, 2, 0)]) :=
    allOf_append argAliases_ok ⟨by
      change E.load 1 72 8 = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := tr) (n := 24) rfl, harg]
      change tr = tr + 0#64
      exact (BitVec.add_zero _).symm, trivial⟩
  have hmatch : Match E treeS m := hDone.st.mt ⟨rfl,rfl,rfl,trivial⟩ trivial trivial halias
  have hb := b26_in_code
  rw [← List.take_append_drop 14 b26] at hb
  obtain ⟨ha,hb⟩ := hb.append
  have ha : b26a.IsInfixAt code b26Offset := ha
  have hb : b26b.IsInfixAt code (b26Offset + b26a.length) := hb
  obtain ⟨hmid, hmem, htr, hrcx, hrsi, hrdx⟩ := ok26a
  refine St.run h (rest := ro) (vs := fun _ ↦ 0) (ret := 0) rfl
    (infix_of ha (by native_decide) hp) exit26a nofun hDone.st.fr hDone.st.same
    (hDone.st.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hmatch hmid (by rw [hmem]; rfl)
    (by native_decide) htr fun st1 hm1 hp1 hs1 _ ↦ ?_
  have hG1 : FormsAt st1.data.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 bl.length).1 :=
    FormsAt.of_same hDone.forms fun j _ ↦ hm1.get?_mem0_ro hwf fun hw ↦ by
      obtain ⟨w, hw, _⟩ := hw
      rw [hmem] at hw
      cases hw
  have ht := NativeRustcVm.ewAt_of_mapped h.tree.1.1.1
  obtain ⟨ht0,ht1,ht2⟩ := NativeRustcVm.ewAt_iff.mp ht
  have e0 : E.load 2 0 8 = (treeA m0).c0.toBitVec :=
    hDone.st.load h (fun _ hq ↦ hq) (r := 2) (j := 0) (o' := 0) h.tree
      (by change some (tr,24) = some (off tr 0,24); rw [off_zero]) (by native_decide)
      (by simpa only [Nat.zero_add, off_zero] using ht0)
  have e1 : E.load 2 8 8 = (treeA m0).c1.toBitVec :=
    hDone.st.load h (fun _ hq ↦ hq) (r := 2) (j := 0) (o' := 8) h.tree
      (by change some (tr,24) = some (off tr 0,24); rw [off_zero]) (by native_decide) ht1
  have e2 : E.load 2 16 8 = (treeA m0).c2.toBitVec :=
    hDone.st.load h (fun _ hq ↦ hq) (r := 2) (j := 0) (o' := 16) h.tree
      (by change some (tr,24) = some (off tr 0,24); rw [off_zero]) (by native_decide) ht2
  have hcalc : knA SL m0 (cA SL m0) + (stA L rows bl Fm SL m0 bl.length).2 +
      onesT SL (ptA m0) bl.length + treeA m0 = t := total_order _ _ _ _
  have v0 : reg st1.data .rcx = t.c0.toBitVec := by
    rw [show reg st1.data .rcx = _ from hm1.regs _ _ hrcx]
    simp only [sumLimb, Sym.eval, table_xor64]
    rw [table_load hDone.st.hd (o := 120) (i := 4) (by native_decide), e0]
    change (V 4).toBitVec ^^^ m.regs.get64 .rax ^^^ m.regs.get64 .r13 ^^^ (treeA m0).c0.toBitVec = _
    rw [hDone.st.hd.reg (r := .rax) (i := 10) (by native_decide), hDone.st.hd.reg (r := .r13) (i := 13) (by native_decide), ← hcalc]
    simp only [V, TV, add_c0, UInt64.toBitVec_xor]
  have v1 : reg st1.data .rsi = t.c1.toBitVec := by
    rw [show reg st1.data .rsi = _ from hm1.regs _ _ hrsi]
    simp only [sumLimb, Sym.eval, table_xor64]
    rw [table_load hDone.st.hd (o := 104) (i := 2) (by native_decide), e1]
    change (V 2).toBitVec ^^^ m.regs.get64 .r9 ^^^ m.regs.get64 .rbp ^^^ (treeA m0).c1.toBitVec = _
    rw [hDone.st.hd.reg (r := .r9) (i := 11) (by native_decide), hDone.st.hd.reg (r := .rbp) (i := 14) (by native_decide), ← hcalc]
    simp only [V, TV, add_c1, UInt64.toBitVec_xor]
  have v2 : reg st1.data .rdx = t.c2.toBitVec := by
    rw [show reg st1.data .rdx = _ from hm1.regs _ _ hrdx]
    simp only [sumLimb, Sym.eval, table_xor64]
    rw [table_load hDone.st.hd (o := 112) (i := 3) (by native_decide), e2]
    change (V 3).toBitVec ^^^ m.regs.get64 .rsi ^^^ m.regs.get64 .rbx ^^^ (treeA m0).c2.toBitVec = _
    rw [hDone.st.hd.reg (r := .rsi) (i := 12) (by native_decide), hDone.st.hd.reg (r := .rbx) (i := 15) (by native_decide), ← hcalc]
    simp only [V, TV, add_c2, UInt64.toBitVec_xor]
  let E1 := frameEnv m0 st1.data F [(out,32)] (fun _ ↦ 0) 0
  have hwf1 : E1.WF := wf1 h.stack le_F hs1.fr.kept h.out.1 h.out.2
  have ho1 : E1.load 0 136 8 = out := hs1.hd.load (r := 0) (o := 136) (i := 5) (by native_decide)
  have hmatch1 : Match E1 outS st1.data := match_ofMachine ⟨rfl,rfl,trivial⟩
    ⟨hs1.fr.rsp_eval,trivial⟩ trivial trivial ⟨by
      change E1.load 0 136 8 = E1.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := out) (n := 32) rfl, ho1]
      change out = out + 0#64
      exact (BitVec.add_zero _).symm, trivial⟩
  obtain ⟨hmid2, htr2, hw0, hw1, hw2, hwtag⟩ := ok26b
  have hkb := infix_of hb (by native_decide) hp
  have hpc1 : st1.pc = Host.addrOf (k + (b26Offset + b26a.length)) := by
    simpa only [PcOk, Nat.add_assoc] using hp1
  refine exec_at hkb exit26b hwf1 nofun hpc1 hmatch1 fun st2 hm2 hp2 ↦ ?_
  have hf2 := Frame.of_block hs1.fr hwf1 hm2 hmid2 slots_le
  have hhd2 := Holds.after (show ((fb m0,F+8) :: [(out,32)]).map Prod.snd = [296,32] from rfl)
    (hs1.hd.reg0 (rs' := [(fb m0,F+8),(out,32)]) (by native_decide) rfl) (by native_decide) hm2 htr2
  have hs2 : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (fb m0) F q ∨ NativeRustcVm.InRange out 32 q) :=
    fun _ hq ↦ hm2.get?_mem0 hwf1 fun hw ↦ hq (NativeRustcVmX64.Sumcheck.written_frame2 hm2
      (writesIn_of_mid hmid2) (belowRet_of_mid hmid2) h.out.1.2 h.frame_nw hw)
  have word0 := wordAt_write_eq hm2 (r := 1) (b := out) (o := 8) rfl (by native_decide) _ hw0 v0
  have word1 := wordAt_write_eq hm2 (r := 1) (b := out) (o := 16) rfl (by native_decide) _ hw1 v1
  have word2 := wordAt_write_eq hm2 (r := 1) (b := out) (o := 24) rfl (by native_decide) _ hw2 v2
  have tagF : WordAt st2.data.dmem (off (fb m0) 56) 1 :=
    wordAt_write_eq hm2 (r := 0) (b := fb m0) (o := 56) rfl (by native_decide) _ hwtag rfl
  have hG2 := FormsAt.of_same hG1 fun i hi ↦ hs2 _ fun hq ↦ hq.elim
    (fun hq ↦ h.outs_frame (.inl (inRange_off_self hi (Nat.le_trans (Nat.le_add_left _ _) h.forms_nw)))
      (NativeRustcVmX64.Bus.inRange_le hq (by native_decide)))
    (NativeRustcVm.Apart.not_inRange_add (Apart.symm' h.outF) h.forms_nw h.out.1.2 hi)
  let E2 := frameEnv m0 st2.data F [(out,32)] (fun _ ↦ 0) 0
  have hwf2 : E2.WF := wf1 h.stack le_F hf2.kept h.out.1 h.out.2
  have ho2 : E2.load 0 136 8 = out := hhd2.load (r := 0) (o := 136) (i := 5) (by native_decide)
  have hmatch2 : Match E2 outS st2.data := match_ofMachine ⟨rfl,rfl,trivial⟩
    ⟨hf2.rsp_eval,trivial⟩ trivial trivial ⟨by
      change E2.load 0 136 8 = E2.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := out) (n := 32) rfl, ho2]
      change out = out + 0#64
      exact (BitVec.add_zero _).symm, trivial⟩
  have hend : b26Offset + b26a.length + b26b.length = b27Offset := by native_decide
  have hpc2 : st2.pc = Host.addrOf (k + b27Offset) := by
    change st2.pc = Host.addrOf (k + (b26Offset + b26a.length) + b26b.length) at hp2
    rwa [Nat.add_assoc k, hend] at hp2
  refine exec_at (infix_of b27_in_code (by native_decide) hp) exit27 hwf2 nofun hpc2 hmatch2
    fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hepi, hwm, hwlow⟩ := ok27
  obtain ⟨hsv, hsp⟩ := Frame.epilogue hf2 hwf2 hm3 hepi
  have hs3 := sameOutside_low hwf2 hm3 (r := 1) (b := out) (N := 32) rfl (by native_decide) hwlow
  have htag : WordAt st3.data.dmem out 1 := by
    have hw := wordAt_write_eq hm3 (r := 1) (b := out) (o := 0) (sz := 32) rfl (by native_decide) _ hwm
      (load_ofMachine (r := 0) rfl tagF)
    rwa [off_zero] at hw
  have keepWord {o : Nat} {w : UInt64} (ho : 8 ≤ o) (hon : o + 8 ≤ 32)
      (hw : WordAt st2.data.dmem (off out o) w) : WordAt st3.data.dmem (off out o) w := by
    refine bytesAt_congr hw fun i hi ↦ ?_
    have hi' : i < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hi
    rw [off_add]
    apply hs3
    have he := inRange_off_iff (b := out) (o := 0) (n := 8) (j := o+i) (by omega) (by omega)
    rw [off_zero] at he
    rw [he]
    omega
  have hG3 := FormsAt.of_same hG2 fun i hi ↦ hs3 _ fun hq ↦
    NativeRustcVm.Apart.not_inRange_add (Apart.symm' h.outF) h.forms_nw h.out.1.2 hi
      (NativeRustcVmX64.Bus.inRange_le hq (by native_decide))
  have hmodel : accumulateSide Fm (reg m0 .rcx).toNat (BA L rows bl) SL (fpsA m0) (wA m0)
      (betaA m0) (ptA m0) (treeA m0) = ((stA L rows bl Fm SL m0 bl.length).1, t) := by
    rw [accumulateSide_eq _ _ _ _ _ _ _ _ _ (by rw [BA_size]; exact h.sl_size), BA_size]
    have hfps : (fpsA m0).size = nA m0 := by simp [fpsA, NativeRustcVm.ewsOf]
    rw [hfps, Nat.min_comm]
  refine .done _ ⟨?_, hsp, ?_⟩
  · change st3.pc = Int64.ofBitVec (E2.load 0 288 8) at hp3
    rw [hp3]; exact hf2.load_ret h.stack le_F
  · change OptEWAt st3.data.dmem out (some (accumulateSide Fm (reg m0 .rcx).toNat (BA L rows bl)
      SL (fpsA m0) (wA m0) (betaA m0) (ptA m0) (treeA m0)).2) ∧
      FormsAt st3.data.dmem (reg m0 .rsi) (accumulateSide Fm (reg m0 .rcx).toNat (BA L rows bl)
      SL (fpsA m0) (wA m0) (betaA m0) (ptA m0) (treeA m0)).1 ∧ _
    rw [hmodel]
    refine ⟨⟨htag, NativeRustcVm.ewAt_iff.mpr ⟨keepWord (by native_decide) (by native_decide) word0, ?_, ?_⟩⟩, hG3, ?_, hsv⟩
    · change WordAt st3.data.dmem (off (off out 8) 8) t.c1
      rw [off_off]; exact keepWord (by native_decide) (by native_decide) word1
    · change WordAt st3.data.dmem (off (off out 8) 16) t.c2
      rw [off_off]; exact keepWord (by native_decide) (by native_decide) word2
    · intro q hq
      have ho : ¬ NativeRustcVm.InRange out 32 q := fun hq' ↦ hq (.inl hq')
      have hf : ¬ outs m0 q := fun hq' ↦ hq' |>.elim (fun ha ↦ hq (.inr (.inl ha)))
        (fun ha ↦ hq (.inr (.inr (.inl ha))))
      have hs : ¬ NativeRustcVm.InRange (stackBelow m0 N) N q := fun hq' ↦ hq (.inr (.inr (.inr hq')))
      exact (hs3 q (fun hx ↦ ho (NativeRustcVmX64.Bus.inRange_le hx (by native_decide)))).trans
        ((hs2 q (fun hx ↦ hx.elim (fun hx ↦ hs (inRange_frame_stack h.sp8 h.spN le_F hx)) ho)).trans
          (hs1.same q (fun hx ↦ hx.elim hf hs)))

end
end NativeRustcVmX64.Bus.AccumulateSide
