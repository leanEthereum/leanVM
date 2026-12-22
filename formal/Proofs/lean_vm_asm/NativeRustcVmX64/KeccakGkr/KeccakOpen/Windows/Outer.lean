module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Second

/-! Compose the two inner window loops and restore the outer loop's live operands. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript hiding rowsBytes
open NativeRustcVm (Region EWsAt SameOutside)
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

set_option linter.concreteInstances false

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m d0 : MachineData} {x : OpenData}

omit [Host] in
theorem slots_size (h0 : Ready a inst claim x m d0) : (x.slotWeights inst).size = 64 := by
  rw [OpenData.slotWeights, eqKernel_size, Array.size_extract, Nat.min_self, h0.ptSize,
    qkeccakSlotBits_eq, Nat.add_sub_cancel_left]
  rfl

/-- `b17`: jump to the final check at 27, or start the next word. -/
theorem next_turn (hp : Placed code k) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} (hv : v ≤ 27) (hpc : st.pc = Host.addrOf (k + b17Offset))
    (hb : Body m st.data) (hn : frameWord m st.data 208 (wnat v)) (h15 : reg st.data .r15 = off (oA m) 104)
    (h0 : WindowInput a inst first claim x m d0)
    (hs : SameOutside d0.dmem st.data.dmem (Changed m temporaries)) :
    WinRun (fun u ↦ Body m u.data ∧ u.data.dmem = st.data.dmem ∧
      if v = 27 then u.pc = Host.addrOf (k + b37Offset) ∧ reg u.data .r15 = off (oA m) 104 ∧
        reg u.data .rbp = x.value.c0.toBitVec ∧ reg u.data .r13 = x.value.c1.toBitVec
      else u.pc = Host.addrOf (k + b18Offset) ∧ EntryRegs m u.data v) st := by
  let E := frameEnv m st.data F [] (fun _ ↦ 0) 0
  have hwf : E.WF := frame_only_wf h.stack hb.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hload : E.load 0 216 8 = wnat v := load_frame hn
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) e17 hwf nofun hpc hm fun u hu hpu ↦ .done _ ?_
  have huv := hb.frameBlock (o' := 8) h.stack hwf hu (by native_decide) (by native_decide)
  have he : u.data.dmem = st.data.dmem := hu.dmem_eq hwf rfl
  have hpu' : u.pc = if v = 27 then Host.addrOf (k + b37Offset) else Host.addrOf (k + b18Offset) := by
    have hl := label_of_infix hp b37_in_code (by rfl : b37.head? = some (.label label_25))
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hload,
      beq_ofNat (show v < 2 ^ 64 by omega) (by decide : 27 < 2 ^ 64), decide_eq_true_iff,
      hl, Nat.add_assoc, b17_next] at hpu
    exact hpu
  refine ⟨huv, he, ?_⟩
  by_cases hv' : v = 27
  · rw [ite_eq_left hv']
    exact ⟨by simpa only [hv', ite_true] using hpu',
      (hu.regs .r15 (.reg .r15) rfl).trans h15,
      (hu.regs .rbp (.load 0 240 8) rfl).trans (load_frame (keep_fixed h hs (by native_decide) (by native_decide) h0.value0)),
      (hu.regs .r13 (.load 0 200 8) rfl).trans (load_frame (keep_fixed h hs (by native_decide) (by native_decide) h0.value1))⟩
  · rw [ite_eq_right hv']
    exact ⟨by simpa only [hv', ite_false] using hpu', (hu.regs .rax (.load 0 216 8) rfl).trans hload,
      (hu.regs .r14 (.load 0 192 8) rfl).trans (load_frame (keep_fixed h hs (by native_decide) (by native_decide) h0.inputWeightsPtr)),
      (hu.regs .r12 (.load 0 112 8) rfl).trans (load_frame (keep_fixed h hs (by native_decide) (by native_decide) h0.slotsPtr))⟩

/-- Finish the first window starting at the outer loop's head. -/
theorem run_first (hp : Placed code k) (hmul : MulSpec) (hkmul : KmulSpec) (h : PreOk a s inst first claim rho m)
    {st : MachineState} {v : Nat} (hv : v < 27) (hpc : st.pc = Host.addrOf (k + b18Offset))
    (hb : Body m st.data) (hr : EntryRegs m st.data v) (h0 : WindowInput a inst first claim x m d0)
    (hs : SameOutside d0.dmem st.data.dmem (Changed m temporaries))
    {row : Array EW} (hn : row.size = 64) (hrow : EWsAt st.data.dmem (committedA m) row.toList) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + b27Offset) ∧ Body m u.data ∧
      TurnWords m u.data v (x.gamma * rho.getD v 0) ∧
      EWsAt u.data.dmem (committedA m) (advance x.gamma rho (x.slotWeights inst) row v (firstWindow v)).toList ∧
      SameOutside st.data.dmem u.data.dmem (Changed m temporaries) ∧ Kept st.data.dmem u.data.dmem) st := by
  have hg := keep_local_ew h hs temp_miss (o := 248) (by native_decide) (by native_decide) h0.ready.gamma
  have hxs := slots_size h0.ready
  have hx := keep_slots h hs hxs h0.slotsAt
  have hco := keep_fixed h hs (by native_decide) (by native_decide) h0.ready.committedPtr
  refine (first_scale hp hmul h hv hpc hb hr hg hx hxs hco).bind fun u ⟨hpu, hu, hut, hus, huk⟩ ↦ ?_
  refine (prepare hp h false (fun hh ↦ nomatch hh) hpu hu).bind fun w ⟨hpw, hwi, hbit, hws, hwk⟩ ↦ ?_
  have hstk := hus.trans' (stack_widen hws (by decide : ∀ i ∈ [64, 72, 80, 88], i ∈ temporaries))
  have hwrow := keep_row h (by native_decide) hstk hn hrow
  have hg' := (wnd_fit v hv).1
  refine (inner_run hp hkmul h false row (firstWindow v).fromBit (firstWindow v).toBit (firstWindow v).len
    (scale x.gamma rho (x.slotWeights inst) v (firstWindow v)) hn hg'.2.1 hg'.2.2.1 hg'.2.2.2 hpw hwi hbit
    (fun i hi ↦ ewsAt_getD hwrow (by rwa [hn]))).mono fun y ⟨hpy, hy, hyr, hys, hyk⟩ ↦ ?_
  exact ⟨hpy, hy,
    keep_turn h (by native_decide) hys (keep_turn h (by native_decide) (stack_changed hws) hut),
    row_ewsAt ((advance_size ..).trans hn) hyr, (stack_changed hstk).trans' (widen hys (by native_decide)),
    kept_trans huk (kept_trans hwk hyk)⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
