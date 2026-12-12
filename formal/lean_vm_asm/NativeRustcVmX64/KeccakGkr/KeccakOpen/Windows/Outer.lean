module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Scale
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Inner

/-! # The outer loop's control and first-window continuation -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript (off SameOutside.mono)
open NativeRustcVm (SameOutside EWsAt)
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {inst rho : Array EW}
  {first claim : KeccakClaimW} {m0 d0 : MachineData} {x : OpenData}

/-- The outer loop reloads the next index and either starts another turn or restores the check operands. -/
theorem next_turn (hp : Placed code k) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} {v : Nat} (hv : v ≤ 21) (hpc : st.pc = Host.addrOf (k + b22Offset))
    (hb : Body m0 st.data) (hn : frameWord m0 st.data 168 (wnat v))
    (h0 : WindowInput a inst first claim x m0 d0)
    (hs : SameOutside d0.dmem st.data.dmem (Changed m0 temporaries)) :
    WinRun (fun st' ↦ Body m0 st'.data ∧ st'.data.dmem = st.data.dmem ∧
      if v = 21 then st'.pc = Host.addrOf (k + b36Offset) ∧
        reg st'.data .r15 = wnat inst.size ∧ reg st'.data .r12 = reg m0 .rsi ∧
        reg st'.data .rbp = x.value.c0.toBitVec ∧ reg st'.data .r13 = x.value.c1.toBitVec
      else st'.pc = Host.addrOf (k + b23Offset) ∧ EntryRegs m0 st'.data v) st := by
  let E := frameEnv m0 st.data F [] (fun _ ↦ 0) 0
  have hwf : E.WF := frame_only_wf h.stack hb.fr.kept
  have hm : Match E frameS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit22 hwf nofun hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hg, hmem, hax, hcx, h15, h12, h13, hbp, hbx⟩ := ok22
  have hbod : Body m0 st'.data := hb.frameBlock h.stack hwf hm' hg (by rw [hmem]; simp)
  have he := hm'.dmem_eq hwf hmem
  have hnload : E.load 0 176 8 = wnat v := load_frame hn
  have htest : (SBool.cmp .eq .W64 (.load 0 176 8) (.lit 21)).eval E = decide (v = 21) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hnload,
      beq_ofNat (show v < 2 ^ 64 by omega) (by decide : 21 < 2 ^ 64)]
  simp only [PcOk, htest] at hpc'
  refine .done _ ⟨hbod, he, ?_⟩
  by_cases hv' : v = 21
  · simp only [hv', ite_true, decide_true] at hpc' ⊢
    exact ⟨hpc'.trans (label_of_infix hp b36_in_code rfl),
      (hm'.regs _ _ h15).trans (load_frame (keep_fixed h hs (by decide) (by decide) h0.instSize)),
      (hm'.regs _ _ h12).trans (load_frame (keep_fixed h hs (by decide) (by decide) h0.instPtr)),
      (hm'.regs _ _ hbp).trans (load_frame (keep_fixed h hs (by decide) (by decide) h0.value0)),
      (hm'.regs _ _ h13).trans (load_frame (keep_fixed h hs (by decide) (by decide) h0.value1))⟩
  · simp only [hv', ite_false, decide_false, Bool.false_eq_true] at hpc' ⊢
    refine ⟨by simpa only [Nat.add_assoc, b22_next] using hpc', (hm'.regs _ _ hax).trans hnload,
      (hm'.regs _ _ hcx).trans (load_frame (keep_fixed h hs (by decide) (by decide) h0.inputWeightsPtr)), ?_⟩
    exact (hm'.regs _ _ hbx).trans rfl

omit [Host] in
theorem slots_size (h0 : Ready a inst claim x m0 d0) : (x.slotWeights inst).size = 64 := by
  rw [OpenData.slotWeights, eqKernel_size, Array.size_extract, Nat.min_self, h0.ptSize,
    qkeccakSlotBits_eq, Nat.add_sub_cancel_left]
  rfl

omit [Host] in
theorem row_ewsAt {d : DataMem} {b : BitVec 64} {xs : Array EW} (hn : xs.size = 64)
    (h : ElemsAt d b (xs.getD · 0) 64) : EWsAt d b xs.toList := by
  apply ElemsAt.ewsAt
  intro i hi
  rw [Array.length_toList, hn] at hi
  simpa only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] using h i hi

/-- Finish the first window starting at the outer loop's head. -/
theorem run_first (hp : Placed code k) (hmul : MulSpec) (h : PreOk a s inst first claim rho m0)
    {st : MachineState} {v : Nat} (hv : v < 21) (hpc : st.pc = Host.addrOf (k + b23Offset))
    (hb : Body m0 st.data) (hr : EntryRegs m0 st.data v)
    (h0 : WindowInput a inst first claim x m0 d0)
    (hs : SameOutside d0.dmem st.data.dmem (Changed m0 temporaries))
    {row : Array EW} (hn : row.size = 64) (hrow : EWsAt st.data.dmem (committedA m0) row.toList) :
    WinRun (fun st' ↦ st'.pc = Host.addrOf (k + b30Offset) ∧ Body m0 st'.data ∧
      TurnWords m0 st'.data v (x.gamma * rho.getD v 0) ∧
      EWsAt st'.data.dmem (committedA m0) (advance x.gamma rho (x.slotWeights inst) row v (firstWindow v)).toList ∧
      SameOutside st.data.dmem st'.data.dmem (Changed m0 temporaries) ∧ Kept st.data.dmem st'.data.dmem) st := by
  have hg0 := keep_fixed h hs (by decide) (by decide) h0.ready.gamma0
  have hg1 := keep_fixed h hs (by decide) (by decide) h0.ready.gamma1
  have hsize := slots_size h0.ready
  refine (first_bounds hp hmul h hv hpc hb hr hg0 hg1).bind fun st1 ⟨hp1, hI, hs1, hk1⟩ ↦ ?_
  have hs1' : SameOutside d0.dmem st1.data.dmem (Changed m0 temporaries) :=
    hs.trans' (widen (hs1.mono fun _ ↦ Or.inr) (by decide : ∀ i ∈ [0, 32], i ∈ temporaries))
  have ht1 := keep_fixed h hs1' (by decide) (by decide) h0.slotsPtr
  have hc1 := keep_fixed h hs1' (by decide) (by decide) h0.ready.committedPtr
  have hxs1 := keep_slots h hs1' hsize h0.slotsAt
  refine (setup_first hp hmul h hv hp1 hI ht1 hc1 hxs1 hsize).bind fun st2 ⟨hp2, hi2, ht2, hs2, hk2⟩ ↦ ?_
  have hrow2 := keep_row h (by decide) hs2 hn (keep_row h (by decide) hs1 hn hrow)
  have hi := (wnd_fit v hv).1
  let w := firstWindow v
  have hrow2' : ElemsAt st2.data.dmem (committedA m0) (row.getD · 0) 64 :=
    fun j hj ↦ ewsAt_getD hrow2 (by rwa [hn])
  refine (inner_run hp hmul h false row w.fromBit w.toBit w.len _ hn hi.2.1 hi.2.2.1 hi.2.2.2 hp2
    hi2.body hi2.lo hi2.cell hi2.hi hi2.count hi2.endPtr hrow2').mono fun st3 ⟨hpc3, hb3, hr3, hs3, hk3⟩ ↦ ?_
  have ht3 : TurnWords m0 st3.data v (x.gamma * rho.getD v 0) :=
    ⟨keep_word h hs3 (by decide) (by decide) (by decide) ht2.idx,
      keep_word h hs3 (by decide) (by decide) (by decide) ht2.next,
      keep_word h hs3 (by decide) (by decide) (by decide) ht2.tablePtr,
      keep_word h hs3 (by decide) (by decide) (by decide) ht2.qlo,
      keep_word h hs3 (by decide) (by decide) (by decide) ht2.qhi⟩
  have hsize' : (advance x.gamma rho (x.slotWeights inst) row v w).size = 64 := (advance_size ..).trans hn
  exact ⟨hpc3, hb3, ht3, row_ewsAt hsize' hr3,
    ((widen (hs1.mono fun _ ↦ Or.inr) (by decide : ∀ i ∈ [0, 32], i ∈ temporaries)).trans'
      (widen (hs2.mono fun _ ↦ Or.inr) (by decide : ∀ i ∈ [0, 24, 152, 160, 168, 176], i ∈ temporaries))).trans'
      (widen hs3 (by decide)), kept_trans hk1 (kept_trans hk2 hk3)⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
