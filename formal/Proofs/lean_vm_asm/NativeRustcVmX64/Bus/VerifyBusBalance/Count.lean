module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Tail

/-! Count side: empty fingerprints, unit weight, and a zero folding challenge. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr NativeRustcVmX64.Bus
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

public section

/-- The pull side has returned `Some`; its total still lives in the reusable option slot. -/
structure AtCount [Labels] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (pub : Vector UInt64 4) (m0 : MachineData)
    (w : Array EW) (beta : EW) (pt tv mem : Array EW) (mf bf value : EW) (bp : Array EW) 
    (s : TState) (d : MachineData) : Prop where
  fr : St m0 88 d
  locals : SideMem m0 L pub w pt tv mem beta mf bf value d.dmem
  outputs : SideOutputs a s m0 (resultOf L pub w beta pt tv mem mf bf value bp) d.dmem
  run : (verifyBusBalance L pub).run s0 = some (resultOf L pub w beta pt tv mem mf bf value bp, s)
  layout : reg d .r14 = reg m0 .rsi
  scratch : reg d .r15 = off (reg m0 .rcx) busScratchOff
  forms : FormsAt d.dmem (reg m0 .rcx) (acc1 L pub w beta pt tv mem mf bf value).1
  fits : FitsUpTo (acc1 L pub w beta pt tv mem mf bf value).1 2
  push : EWAt d.dmem (loc m0 240) (acc0 L pub w beta pt tv mem value).2
  pull : EWAt d.dmem (loc m0 160) (acc1 L pub w beta pt tv mem mf bf value).2

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData} {k : Nat}

theorem count_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmX64.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {w : Array EW} {beta : EW} {pt tv mem : Array EW} {mf bf value : EW} {bp : Array EW}
    {s : TState} {d : MachineData} (hi : AtCount a s0 L pub m0 w beta pt tv mem mf bf value bp s d) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨d, Host.addrOf (k + b57Offset)⟩ := by
  have hS := pre_stack h
  let E := frameEnv m0 d 6976 [] (fun _ ↦ 0) (Host.addrOf (k + b57Offset + b57.length)).toBitVec
  have hwf : E.WF := wf0 h hi.fr.frame.kept
  refine exec_then (infix_of b57_in_code (by simp [b57]) hp) exit_b57 hwf (fun _ _ ↦ rfl)
    (match_fS hi.fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hW, hM, hwr, hdi, hsi, hdx, hcx, h8, h9⟩ := ok_b57
  have hf : St m0 0 st.data := hi.fr.blk hS hwf hm hmid (fun _ ↦ wr0 hS hW (by decide))
  have hs : NativeRustcVm.SameOutside d.dmem st.data.dmem (NativeRustcVm.InRange (stackBelow m0 NN) NN) :=
    NativeRustcVm.SameOutside.mono (blk_same hS hwf hm hW (by decide)) fun _ ↦ frame_stack hS
  have hK := keepIv_block' hwf hm (writesIn_of_mid hmid) (by decide) hM
  have A := hi.locals.of_keep (keep_side_append hK)
  have hout := stack_outputs h hi.outputs (hm.kept hwf) hs
  have hF := forms_stack h hi.forms hs
  have ht0 : EWAt st.data.dmem (loc m0 240) (acc0 L pub w beta pt tv mem value).2 :=
    EWAt.of_same hi.push (hK.sameIn (by decide : (240, 264) ∈ sideIv ++ [(240, 264)])
      (by decide) (by decide)) (le_refl 24)
  have ht1 : EWAt st.data.dmem (loc m0 264) (acc1 L pub w beta pt tv mem mf bf value).2 :=
    copy_ew hm rfl (by decide) (fun p hp ↦ hwr p (List.mem_append_right _ hp)) hi.pull
  have sa {i : Nat} {v : Sym} {x : UInt64} (hI : (8 + 8*i, v) ∈ countWords) (hL : 8 + 8*i + 8 ≤ 6984)
      (he : v.eval E = x.toBitVec) : stackArg st.data i = x.toBitVec :=
    stackArg_at hf.frame.sp (by
      simp only [Nat.zero_add]
      exact write_loc hm hL (hwr.find (List.mem_append_left _ hI)) he)
  have a0 : stackArg st.data 0 = reg m0 .rsi := sa (v := .reg .r14) (x := UInt64.ofBitVec (reg m0 .rsi))
    (by decide) (by decide) hi.layout
  have a1 : stackArg st.data 1 = loc m0 6040 := sa (v := .ptr 0 6040) (x := UInt64.ofBitVec (loc m0 6040))
    (by decide) (by decide) (eval_loc _)
  have a3 : stackArg st.data 3 = 0 := sa (v := .lit 0) (x := 0) (by decide) (by decide) rfl
  have a4 : stackArg st.data 4 = rodataAddr .one := sa (v := .label (NativeRustcVmX64.itemLabel .one))
    (x := UInt64.ofBitVec (rodataAddr .one)) (by decide) (by decide) rfl
  have a5 : stackArg st.data 5 = 1 := sa (v := .lit 1) (x := 1) (by decide) (by decide) rfl
  have a6 : stackArg st.data 6 = rodataAddr .zero := sa (v := .label (NativeRustcVmX64.itemLabel .zero))
    (x := UInt64.ofBitVec (rodataAddr .zero)) (by decide) (by decide) rfl
  have a7 : stackArg st.data 7 = loc m0 2368 := sa (v := .load 0 96 8) (x := UInt64.ofBitVec (loc m0 2368))
    (by decide) (by decide) (load_loc hi.locals.pointPtr)
  have a8 : (stackArg st.data 8).toNat = pt.size :=
    (congrArg BitVec.toNat (sa (i := 8) (v := .load 0 88 8) (x := pt.size.toUInt64) (by decide) (by decide)
      (load_loc hi.locals.pointLen))).trans (point_len_nat A.pointSize)
  have a9 : stackArg st.data 9 = loc m0 2336 := sa (v := .ptr 0 2336) (x := UInt64.ofBitVec (loc m0 2336))
    (by decide) (by decide) (eval_loc _)
  have x0 : reg st.data .rdi = loc m0 416 := (hm.regs .rdi _ hdi).trans (eval_loc _)
  have x1 : reg st.data .rsi = reg m0 .rcx := by
    refine (hm.regs .rsi _ hsi).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc hi.locals.busPtr, UInt64.toBitVec_ofBitVec]
  have x2 : reg st.data .rdx = off (reg m0 .rcx) busScratchOff := (hm.regs .rdx _ hdx).trans hi.scratch
  have x3 : (reg st.data .rcx).toNat = 2 := congrArg BitVec.toNat (hm.regs .rcx _ hcx)
  have x4 : reg st.data .r8 = rodataAddr .countBlocks := hm.regs .r8 _ h8
  have x5 : (reg st.data .r9).toNat = (sideBlocks 2).length :=
    (congrArg BitVec.toNat (hm.regs .r9 _ h9)).trans side2_len.symm
  have h1 : EWAt st.data.dmem (rodataAddr .one) 1 :=
    show NativeRustcVm.BytesAt st.data.dmem (rodataAddr .one) (NativeRustcVm.ewBytes 1) from
      (cal_ro h hf (by decide) le_acc NativeRustcVm.Data.Item.one).1
  have h0 : EWAt st.data.dmem (rodataAddr .zero) 0 :=
    show NativeRustcVm.BytesAt st.data.dmem (rodataAddr .zero) (NativeRustcVm.ewBytes 0) from
      (cal_ro h hf (by decide) le_acc NativeRustcVm.Data.Item.zero).1
  have hTree : EWAt st.data.dmem (loc m0 2336) (tv.getD 2 0) := side_tree A (i := 2) (by decide)
  have hpc' : st.pc = Labels.label NativeRustcVmX64.Vm.AccumulateSide.entryLabel ∧
      retOf st.data = Host.addrOf (k + b58Offset) := by
    change st.pc = _ ∧ retOf st.data = Host.addrOf (k + b57Offset + b57.length) at hpc
    rwa [Nat.add_assoc, show b57Offset + b57.length = b58Offset by decide +kernel] at hpc
  have sizeL : (countL L).tables.size = (sideBlocks 2).length := by
    obtain ⟨rows, _, _, _, hbb⟩ := (pre_lay h).rows
    rw [busLayout_tables_size, show L.count = sideOf L 2 from rfl, ← sideOf_eq hbb 2,
      List.size_toArray, List.length_map]
  refine accCall h hacc hf hpc' (side := 2) (by decide) (it := .countBlocks) rfl
    (by decide) (by decide) (by decide) (by decide) A.countLayout
    sizeL
    hF hi.fits x0 x1 x2 x3 x4 x5 a0 a1 ?_ ?_ ?_ ?_ ?_ ?_
    (fps := #[]) (w := #[1]) (pt := pt) (beta := 0) (tree := tv.getD 2 0) ?_ ?_ ?_ ?_ ?_
    fun m fr hz hF' _ hsm hk _ ↦ ?_
  · simp [a3]
  · rw [a4, a5]; exact accRodataIn h hf .one (by decide)
  · rw [a6]; exact accRodataIn h hf .zero (by decide)
  · rw [a7, a8]; exact accLocalIn h hf (by decide) (by have := A.pointSize; omega)
  · rw [a8]; exact Nat.lt_succ_of_le A.pointSize
  · rw [a9]; exact accLocalIn h hf (by decide) (by decide)
  · rw [a3]; rfl
  · rw [a4]; exact slice_at (by rw [a5]; decide) (NativeRustcVm.ewsAt_cons_iff.mpr ⟨h1, NativeRustcVm.ewsAt_nil _ _⟩)
  · rw [a6]; exact NativeRustcVm.ewOf_of_ewAt h0
  · rw [a7]; exact slice_at a8 A.point
  · rw [a9]; exact NativeRustcVm.ewOf_of_ewAt hTree
  · change OptEWAt m.dmem (loc m0 416) (some (acc2 L pub w beta pt tv mem mf bf value).2) at hz
    change FormsAt m.dmem (reg m0 .rcx) (acc2 L pub w beta pt tv mem mf bf value).1 at hF'
    have hK' := keep_acc_call h hf.frame.sp (by decide : 416 + 32 ≤ 6976) hsm
      (ivs := sideIv ++ [(240, 288)]) (by decide) (by decide) (by decide)
    have hs' := A.of_keep (keep_side_append hK')
    have hout' := acc_outputs h hf.frame.sp (by decide) hout hk hsm
    have ht0' : EWAt m.dmem (loc m0 240) (acc0 L pub w beta pt tv mem value).2 :=
      EWAt.of_same ht0 (hK'.sameIn (by decide : (240, 288) ∈ sideIv ++ [(240, 288)])
        (by decide) (by decide)) (le_refl 24)
    have ht1' : EWAt m.dmem (loc m0 264) (acc1 L pub w beta pt tv mem mf bf value).2 :=
      EWAt.of_same ht1 (hK'.sameIn (by decide : (240, 288) ∈ sideIv ++ [(240, 288)])
        (by decide) (by decide)) (le_refl 24)
    refine side_test hp h b58_in_code (by simp [b58]) (next := b59Offset) (by decide +kernel) exit_b58 ok_b58 fr
      (tag8_false hz.1) fun m' fr' hd _ ↦ ?_
    refine tail_spec hp h hext ⟨fr', hi.run, hd.symm ▸ hout', hd.symm ▸ hF', rfl,
      hs'.pointSize, hd.symm ▸ hs'.point, hd.symm ▸ hs'.pointPtr, hd.symm ▸ hs'.busPtr,
      hd.symm ▸ hs'.pointLen, hd.symm ▸ ht0', hd.symm ▸ ht1', hd.symm ▸ (by
        have he := hz.2
        rw [off_off] at he
        exact he)⟩

end

end NativeRustcVmX64.Bus.VerifyBusBalance
