module

public import NativeRustcVmArm.Bus.Fingerprints.Memory
public import NativeVm.Equiv.Field

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Fingerprints
open NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVmArm.Layout (infix_of)
open NativeRustcVmArm.Bus.Gkr (at_pc keep_block)
open NativeVm.Equiv (mulX_eq_kmul K_ofLane_injective K_ofLane_kpow K_ofLane_kmul)
open NativeRustcVm (EWAt EWsAt WordAt ewOf wordOf ewsOf)

public section

variable [Host] {m0 m : MachineData} {k : Nat}

omit [Host] in
private theorem keepTwo {m m' : MachineData} (h : Pre m0) (hf : Frame m0 m)
    (hs : Changes m m' dotStack (loc m0 224) 24) {i : Nat} {e : EW}
    (ho : i + 24 ≤ 72) (he : EWAt m.dmem (out m0 i) e) : EWAt m'.dmem (out m0 i) e :=
  keepDot h hf hs he ho fun j hj hq ↦ by
    have hb : InRange (fb m0) 400 (out m0 i + BitVec.ofNat 64 j) := by
      obtain ⟨l, hl, haddr⟩ := NativeRustcVm.InRange.exists hq
      rw [haddr, NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add (by omega) (by native_decide)
    exact outputApart h (by rw [NativeRustcVm.addr_add_add]; exact NativeRustcVm.inRange_add (by omega) (by native_decide)) hb

/-- After the last dot, xor the saved share into the bytecode fingerprint and restore the ABI. -/
theorem finish (hp : Placed code k) (h : Pre m0) (hf : Frame m0 m) (hr : Regs m0 m)
    (h0 : EWAt m.dmem (out m0 0) (stateFp m0)) (h1 : EWAt m.dmem (out m0 24) (memFp m0))
    (h2 : EWAt m.dmem (loc m0 224) (bcFp m0)) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have hb := splitBlock (n := 4) (infix_of b3_in_code (by native_decide) hp) (by native_decide)
  refine argBlock h hf h.share.1 hr.x20 hb.1 run_share rfl (by native_decide) (by native_decide) fun st fs hs hso pc ↦ ?_
  obtain ⟨l0, l1, l2⟩ := NativeRustcVm.ewAt_iff.mp h2
  rw [NativeRustcVm.addr_add_add] at l1 l2
  have hx8 : st.data.regs.getXReg .X8 = (bcFp m0).c0 :=
    UInt64.toBitVec_inj.mp ((hs.regs .X8 (.load 0 224 8) rfl).trans (Transcript.load_ofMachine rfl l0))
  have hx11 : st.data.regs.getXReg .X11 = (bcFp m0).c1 :=
    UInt64.toBitVec_inj.mp ((hs.regs .X11 (.load 0 232 8) rfl).trans (Transcript.load_ofMachine rfl l1))
  have hx13 : st.data.regs.getXReg .X13 = (bcFp m0).c2 :=
    UInt64.toBitVec_inj.mp ((hs.regs .X13 (.load 0 240 8) rfl).trans (Transcript.load_ofMachine rfl l2))
  have hx9 : st.data.regs.getXReg .X9 = (inp m0 m0.regs.X5).c0 := by
    have e := (hs.regs .X9 (.load 1 0 8) rfl).trans (inputWord h hf h.share (by decide : 0 + 8 ≤ 24))
    rw [NativeRustcVm.addr_add_zero] at e
    exact UInt64.toBitVec_inj.mp e
  have hx10 : st.data.regs.getXReg .X10 = (inp m0 m0.regs.X5).c1 :=
    UInt64.toBitVec_inj.mp ((hs.regs .X10 (.load 1 8 8) rfl).trans (inputWord h hf h.share (by native_decide)))
  have hx12 : st.data.regs.getXReg .X12 = (inp m0 m0.regs.X5).c2 :=
    UInt64.toBitVec_inj.mp ((hs.regs .X12 (.load 1 16 8) rfl).trans (inputWord h hf h.share (by native_decide)))
  have hx19 : st.data.regs.getXReg .X19 = m0.regs.X0 := (Bus.mov_reg hs rfl).trans hr.x19
  have ex := Bus.match_frame2 (r := .X19) (n := 72) h.stack frame_le rfl fs.sp
  rw [hx19] at ex
  have hwf := Bus.wf_frame2 h.stack frame_le fs.kept h.output.1 h.output.2
  refine at_pc pc ?_
  refine exec_then hb.2 run_exit hwf ex fun st' hm' pc' ↦ ?_
  have hW : ∀ w ∈ (Bus.after (b3.drop 4) (argS .X19 72)).mem, w.r = 1 ∧ w.off + w.n ≤ 72 := by
    rw [Bus.after_eq run_exit]; native_decide
  rw [Bus.after_eq run_exit] at hW
  have sw : SameOutside st.data.dmem st'.data.dmem (InRange m0.regs.X0.toBitVec 72) :=
    NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun _ hq ↦
      Written.inRange (r := 1) rfl h.output.1.2 hW hq
  have hw0 := Bus.wordAt_write hm' (r := 1) (o := 48) rfl (by native_decide)
    (v := .bin .eor .W64 (.reg .X8) (.reg .X9)) (by native_decide)
  have hw1 := Bus.wordAt_write hm' (r := 1) (o := 56) rfl (by native_decide)
    (v := .bin .eor .W64 (.reg .X11) (.reg .X10)) (by native_decide)
  have hw2 := Bus.wordAt_write hm' (r := 1) (o := 64) rfl (by native_decide)
    (v := .bin .eor .W64 (.reg .X13) (.reg .X12)) (by native_decide)
  simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64, Env.ofMachine_regs,
    hx8, hx9, hx11, hx10, hx13, hx12] at hw0 hw1 hw2
  have third : EWAt st'.data.dmem (out m0 48) (bcFp m0 + inp m0 m0.regs.X5) := by
    rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    exact ⟨hw0, hw1, hw2⟩
  have keptOut {o : Nat} {e : EW} (ho : o + 24 ≤ 48) (he : EWAt m.dmem (out m0 o) e) :
      EWAt st'.data.dmem (out m0 o) e := by
    refine keep_block hm' hwf (sizes := [400, 72]) rfl (r := 1) rfl (by omega : o + 24 ≤ 72)
      ?_ (by rw [NativeRustcVm.length_ewBytes]) (keepOutput h he (by omega) hso)
    intro w hw
    have he : ∀ w ∈ (Bus.after (b3.drop 4) (argS .X19 72)).mem, w.r = 1 ∧ 48 ≤ w.off := by
      rw [Bus.after_eq run_exit]; native_decide
    rw [Bus.after_eq run_exit] at he
    exact .inl ⟨(he w hw).1, .inr (by have := (he w hw).2; omega)⟩
  have first := keptOut (by decide : 0 + 24 ≤ 48) h0
  have second := keptOut (by decide : 24 + 24 ≤ 48) h1
  have hret := fs.exit hm' hwf (by native_decide)
  simp only [PcOk] at pc'
  refine .done _ ⟨pc'.trans hret.1, ?_, ?_, hret.2⟩
  · have hresult : EWsAt st'.data.dmem m0.regs.X0.toBitVec
        [stateFp m0, memFp m0, bcFp m0 + inp m0 m0.regs.X5] := by
      rw [show [stateFp m0, memFp m0, bcFp m0 + inp m0 m0.regs.X5] =
        [stateFp m0] ++ [memFp m0] ++ [bcFp m0 + inp m0 m0.regs.X5] from rfl, List.append_assoc,
        NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append]
      simp only [List.length_singleton, Nat.mul_one, NativeRustcVm.ewsAt_singleton,
        NativeRustcVm.addr_add_add]
      exact ⟨by simpa only [out, NativeRustcVm.addr_add_zero] using first, second, third⟩
    simpa only [memFp, memTerms, List.append_toArray, Array.toArray_toList] using hresult
  · intro q hq
    rw [sw q (fun h' ↦ hq (.inl h')), Bus.Fr.changes fs (fun _ hq ↦ hq) q hq]

/-- The first scratch tuple in this phase contains the bytecode index and its count. -/
theorem bytecode (hp : Placed code k) (h : Pre m0) (hd : DotSpec) (hf : Frame m0 m) (hr : Regs m0 m)
    (h0 : EWAt m.dmem (out m0 0) (stateFp m0)) (h1 : EWAt m.dmem (out m0 24) (memFp m0)) :
    Eventually (step1 Host.exe) (Goal m0) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have hb := splitBlock (n := 11) (infix_of b2_in_code (by native_decide) hp) (by native_decide)
  refine argBlock h hf h.bcIndex.1 hr.x22 hb.1 run_bcIndex rfl (by native_decide) (by native_decide) fun s1 f1 hm1 hs1 pc1 ↦ ?_
  have x26 : s1.data.regs.getXReg .X26 = stackArg m0 0 := (Bus.mov_reg hm1 rfl).trans hr.x26
  have w248 := writeLoc hm1 248 (by native_decide) (v := .lit 4) (y := 4) (by native_decide) rfl
  have w256 := writeLoc hm1 256 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w264 := writeLoc hm1 264 (by native_decide) (v := .lit 0) (y := 0) (by native_decide) rfl
  have w272 := writeLoc hm1 272 (by native_decide) (v := .load 1 0 8) (by native_decide) (inputWord h hf h.bcIndex (by native_decide))
  have w280 := writeLoc hm1 280 (by native_decide) (v := .load 1 8 8) (by native_decide) (inputWord h hf h.bcIndex (by native_decide))
  have w288 := writeLoc hm1 288 (by native_decide) (v := .load 1 16 8) (by native_decide) (inputWord h hf h.bcIndex (by native_decide))
  refine at_pc pc1 ?_
  refine argBlock h f1 h.bcCount.1 x26 hb.2 run_bcCount rfl (by native_decide) (by native_decide) fun s2 f2 hm2 hs2 pc2 ↦ ?_
  have w296 := writeLoc hm2 296 (by native_decide) (v := .load 1 0 8) (by native_decide) (inputWord h f1 h.bcCount (by native_decide))
  have w304 := writeLoc hm2 304 (by native_decide) (v := .load 1 8 8) (by native_decide) (inputWord h f1 h.bcCount (by native_decide))
  have w312 := writeLoc hm2 312 (by native_decide) (v := .load 1 16 8) (by native_decide) (inputWord h f1 h.bcCount (by native_decide))
  rw [NativeRustcVm.addr_add_zero] at w272 w296
  have w248' := keepLoc hm2 w248 (by native_decide) (by native_decide)
  have w256' := keepLoc hm2 w256 (by native_decide) (by native_decide)
  have w264' := keepLoc hm2 w264 (by native_decide) (by native_decide)
  have w272' := keepLoc hm2 w272 (by native_decide) (by native_decide)
  have w280' := keepLoc hm2 w280 (by native_decide) (by native_decide)
  have w288' := keepLoc hm2 w288 (by native_decide) (by native_decide)
  have hg : sepBytecodeW = ⟨4, 0, 0⟩ := by
    have hmul : kmul 2 2 = 4 := (mulX_eq_kmul 2).symm.trans (by native_decide)
    have hk : gpowK 2 = 4 := by
      apply K_ofLane_injective
      rw [gpowK, K_ofLane_kpow, pow_two, ← K_ofLane_kmul, hmul]
    rw [sepBytecodeW, gpow, hk]
    rfl
  have hbuf : EWsAt s2.data.dmem (loc m0 248) (bcTerms m0) := by
    unfold bcTerms
    rw [hg]
    refine Bus.ewsAt_of_words _ fun i hi ↦ ?_
    change i < 3 at hi
    simp only [loc, NativeRustcVm.addr_add_add]
    match i, hi with
    | 0, _ => exact ⟨w248', w256', w264'⟩
    | 1, _ => exact ⟨w272', w280', w288'⟩
    | 2, _ => exact ⟨w296, w304, w312⟩
  have e0 : s2.data.regs.X0.toBitVec = loc m0 224 := by
    change (s2.data.regs.getXReg .X0).toBitVec = _
    rw [Bus.mov_reg hm2 rfl]; exact hm1.regs .X0 (.ptr 0 224) rfl
  have ha : DotArgs m0 248 3 s2.data := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Bus.mov_reg hm2 (r := .X1) (r' := .X1) rfl).trans
        ((Bus.mov_reg hm1 (r := .X1) (r' := .X21) rfl).trans hr.x21)
    · change (s2.data.regs.getXReg .X2).toNat = _
      rw [Bus.mov_reg hm2 rfl]; exact congrArg BitVec.toNat (hm1.regs .X2 (.lit 3) rfl)
    · change (s2.data.regs.getXReg .X3).toBitVec = _
      rw [Bus.mov_reg hm2 rfl]; exact hm1.regs .X3 (.ptr 0 248) rfl
    · change (s2.data.regs.getXReg .X4).toNat = _
      rw [Bus.mov_reg hm2 rfl]; exact congrArg BitVec.toNat (hm1.regs .X4 (.lit 3) rfl)
  have r2 : Regs m0 s2.data := ⟨
    (Bus.mov_reg hm2 rfl).trans ((Bus.mov_reg hm1 rfl).trans hr.x19),
    (Bus.mov_reg hm2 rfl).trans ((Bus.mov_reg hm1 rfl).trans hr.x20),
    (Bus.mov_reg hm2 rfl).trans ((Bus.mov_reg hm1 rfl).trans hr.x21),
    (Bus.mov_reg hm2 rfl).trans (argReg hm1 rfl),
    (Bus.mov_reg hm2 rfl).trans ((Bus.mov_reg hm1 rfl).trans hr.x23),
    (Bus.mov_reg hm2 rfl).trans ((Bus.mov_reg hm1 rfl).trans hr.x24),
    (Bus.mov_reg hm2 rfl).trans ((Bus.mov_reg hm1 rfl).trans hr.x25),
    argReg hm2 rfl⟩
  have first := keepOutput h (keepOutput h h0 (by native_decide) hs1) (by native_decide) hs2
  have second := keepOutput h (keepOutput h h1 (by native_decide) hs1) (by native_decide) hs2
  exact dotLocal h hd f2 ha hbuf rfl e0 pc2 fun m' ff ex cs hch ↦
    finish hp h ff (r2.call cs) (keepTwo h f2 hch (by native_decide) first) (keepTwo h f2 hch (by native_decide) second) ex

end
end NativeRustcVmArm.Bus.Fingerprints
