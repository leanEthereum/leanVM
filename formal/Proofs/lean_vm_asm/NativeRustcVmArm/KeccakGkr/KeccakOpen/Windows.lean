module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Slots
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Base
public meta import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.KeccakOpen NativeVm.Math.Keccak LeanVM.Protocol.Verifier
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (off addInputWindows)

set_option Elab.async false

sym_block word17 := exec b17 bodyS
sym_block word27 := exec b27 bodyS
sym_block word34 := exec b34 bodyS

public section

variable [Host] {a : Region} {s t : TState} {inst iw slots inputs row p sl : Array EW}
  {first claim : KeccakClaimW} {m : MachineData} {k : Nat} {gamma value : EW} {v : Nat}

private structure WordDone (a : Region) (m : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (iw slots inputs row : Array EW) (v : Nat) (st : MachineData) : Prop where
  fixed : Fixed a m t p sl gamma value iw slots inputs st
  next : WordAt st.dmem (loc m 104) (v + 1).toUInt64
  x19 : st.regs.X19.toBitVec = scA m
  x23 : st.regs.X23.toBitVec = oA m
  row : EWsAt st.dmem (comRowA m) row.toList

private theorem restore (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hiw : iw.size = 27) (hs : slots.size = 64) (hin : inputs.size = 64)
    (hv : v < 27) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b17Offset))
    (H : WordDone a m t p sl gamma value iw slots inputs row v st.data) :
    Eventually (step1 Host.exe) (fun u ↦
      (u.pc = Host.addrOf (k + b18Offset) ∧ v + 1 < 27 ∧
        WordHead a m t p sl gamma value iw slots inputs row (v + 1) u.data) ∨
      (u.pc = Host.addrOf (k + Check.entryOff) ∧ v + 1 = 27 ∧
        Fixed a m t p sl gamma value iw slots inputs u.data ∧ Check.Ready m gamma value u.data ∧
        EWsAt u.data.dmem (comRowA m) row.toList)) st := by
  let env := frameEnv m st.data
  obtain ⟨hwf, hm0⟩ := frame_match h H.fixed.body
  have ln : env.load 0 104 8 = BitVec.ofNat 64 (v + 1) := load_word H.next
  refine exec_at (b17_in_code.trans hp.1 (by simp [b17])) word17 hwf hpc hm0 fun u hm hpU ↦ .done _ ?_
  have hb := H.fixed.body.of_block hm0 hm hwf rfl all_slots (by native_decide)
  have hd : u.data.dmem = st.data.dmem := hm.dmem_eq hwf rfl
  have F := H.fixed.advance h (hiw.trans wordCount.symm) hs hin hb
    (by rw [hd]; exact fun _ hh ↦ hh) (by rw [hd]; exact fun _ _ ↦ rfl)
  simp only [PcOk] at hpU
  sym_simp at hpU
  rw [ln, nat_beq (by omega) (by decide : 27 < 2 ^ 64)] at hpU
  by_cases e : v + 1 = 27
  · simp only [e, decide_true, ↓reduceIte] at hpU
    refine .inr ⟨hpU.trans (hp.label (j := b37Offset) label_20_at), e, F, ?_, by rw [hd]; exact H.row⟩
    exact ⟨(hm.regs .X19 (.reg .X19) rfl).trans H.x19, (hm.regs .X23 (.reg .X23) rfl).trans H.x23,
      (hm.regs .X25 _ rfl).trans ((load_word H.fixed.w56).trans (UInt64.toBitVec_ofBitVec _)),
      F.data.w8, F.data.w16, F.data.w24, F.data.w32, F.data.w40, F.data.w48, F.data.w96,
      F.data.w128, F.data.w136, F.data.gammaAt⟩
  · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte] at hpU
    exact .inl ⟨hpU, by omega, F, (hm.regs .X9 _ rfl).trans ln,
      (hm.regs .X22 _ rfl).trans ((load_word H.fixed.w88).trans (UInt64.toBitVec_ofBitVec _)),
      by rw [hd]; exact H.row⟩

private theorem word_step (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hkmul : KmulSpec) (hiw : iw.size = 27) (hs : slots.size = 64)
    (hin : inputs.size = 64) (hrow : row.size = 64) (hv : v < 27) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b18Offset))
    (H : WordHead a m t p sl gamma value iw slots inputs (wordPrefix gamma iw slots row v) v st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b17Offset) ∧
      WordDone a m t p sl gamma value iw slots inputs (wordPrefix gamma iw slots row (v + 1)) v u.data) st := by
  have hpref : (wordPrefix gamma iw slots row v).size = 64 := (wordsPrefix_size ..).trans hrow
  have hfirst := first_fits hv
  refine (front_run hp h hmul hiw hs hin hpref hv hpc H).bind fun u ⟨hpcU, H₁, hf, hl⟩ ↦ ?_
  refine (first_slot_run hp h hmul hiw hs hin hpref hv hpcU H₁ hf hl).bind
    fun x ⟨hpcX, F, S, Ix, X⟩ ↦ ?_
  refine (bit_loop .first hp h hkmul hpref hfirst.2.2.1 hfirst.2.2.2 0 (Nat.zero_le _)
    (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt hfirst.2.1))]; exact hpcX) X).bind
    fun y ⟨hpcY, Y, hk, hw⟩ ↦ ?_
  have F' := F.advance h (hiw.trans wordCount.symm) hs hin Y.body hk
    (NativeRustcVm.SameOutside.mono hw (fun _ z ↦ .inl z))
  have S' := S.keep_bits h hw
  have Ix' := word_keep_bits h (by native_decide) Ix hw
  let env := frameEnv m y.data
  obtain ⟨hwf, hm0⟩ := frame_match h Y.body
  have li : env.load 0 120 8 = BitVec.ofNat 64 v := load_word Ix'
  refine exec_at (b27_in_code.trans hp.1 (by simp [b27])) word27 hwf hpcY hm0 fun z mz hpZ ↦ ?_
  have bZ := Y.body.of_block hm0 mz hwf rfl all_slots (by native_decide)
  have dZ : z.data.dmem = y.data.dmem := mz.dmem_eq hwf rfl
  have FZ := F'.advance h (hiw.trans wordCount.symm) hs hin bZ
    (by rw [dZ]; exact fun _ hh ↦ hh) (by rw [dZ]; exact fun _ _ ↦ rfl)
  have SZ : WindowSave m gamma iw v z.data :=
    ⟨by rw [dZ]; exact S'.record, by rw [dZ]; exact S'.next, by rw [dZ]; exact S'.product⟩
  have z19 : z.data.regs.X19.toBitVec = scA m :=
    (mz.regs .X19 _ rfl).trans ((load_word F'.w112).trans (UInt64.toBitVec_ofBitVec _))
  have z23 : z.data.regs.X23.toBitVec = oA m :=
    (mz.regs .X23 _ rfl).trans ((load_word F'.w64).trans (UInt64.toBitVec_ofBitVec _))
  simp only [PcOk, SBool.eval] at hpZ
  sym_simp at hpZ
  rw [li] at hpZ
  by_cases split : splitWord v
  · have hc : (BitVec.setWidth 32 ((132284415#64).ushiftRight
        ((BitVec.ofNat 64 v).toNat % RegWidth.W64.bits))).getLsbD 0 = false :=
      Bool.eq_false_iff.mpr fun e ↦ (mask_second hv).mp e split
    rw [hc] at hpZ
    simp only [Bool.false_eq_true, ↓reduceIte] at hpZ
    let lo := window (wordPrefix gamma iw slots row v) (firstWin v) (scale gamma iw slots v (firstWin v))
    have hlo : lo.size = 64 := (windowPrefix_size ..).trans hpref
    have zo : z.data.regs.X24.toBitVec = 1#64 :=
      (mz.regs .X24 (.reg .X24) rfl).trans (Y.one (.inl (Nat.ne_of_gt hfirst.2.1)))
    have hr : EWsAt z.data.dmem (comRowA m) lo.toList := by rw [dZ]; exact Y.row
    refine (second_slot_run hp h hmul hiw hs hin hlo hv split hpZ FZ SZ zo z23 hr).bind
      fun u ⟨hpcU, FU, SU, U⟩ ↦ ?_
    have hsecond := second_fits hv split
    have hbound : (secondWin v).fromBit + (secondWin v).len ≤ 64 := by
      rw [hsecond.2.2.1, Nat.zero_add]; have := hsecond.2.2.2; omega
    refine (bit_loop .second hp h hkmul hlo hbound hsecond.2.2.2 0 (Nat.zero_le _)
      (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt hsecond.2.1))]; exact hpcU) U).bind
      fun w ⟨hpW, W, hkw, hww⟩ ↦ ?_
    have fW := FU.advance h (hiw.trans wordCount.symm) hs hin W.body hkw
      (NativeRustcVm.SameOutside.mono hww (fun _ z ↦ .inl z))
    have sW := SU.keep_bits h hww
    obtain ⟨wfW, hmW⟩ := frame_match h W.body
    refine exec_at (b34_in_code.trans hp.1 (by simp [b34])) word34 wfW hpW hmW
      fun out mo hpo ↦ .done _ ?_
    have hb := W.body.of_block hmW mo wfW rfl all_slots (by native_decide)
    have hd : out.data.dmem = w.data.dmem := mo.dmem_eq wfW rfl
    have fO := fW.advance h (hiw.trans wordCount.symm) hs hin hb
      (by rw [hd]; exact fun _ hh ↦ hh) (by rw [hd]; exact fun _ _ ↦ rfl)
    refine ⟨hpo.trans (hp.label (j := b17Offset) label_9_at), fO, by rw [hd]; exact sW.next,
      (mo.regs .X19 _ rfl).trans ((load_word fW.w112).trans (UInt64.toBitVec_ofBitVec _)),
      (mo.regs .X23 (.reg .X22) rfl).trans (W.x22 rfl), ?_⟩
    rw [hd, prefix_succ _ _ _ _ hv, ite_eq_left split]
    exact W.row
  · have hc := (mask_second hv).2 split
    rw [hc] at hpZ
    simp only [↓reduceIte] at hpZ
    refine .done _ ⟨hpZ.trans (hp.label (j := b17Offset) label_9_at), FZ, SZ.next, z19, z23, ?_⟩
    rw [dZ, prefix_succ _ _ _ _ hv, ite_eq_right split]
    exact Y.row

private theorem loop (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hkmul : KmulSpec) (hiw : iw.size = 27) (hs : slots.size = 64)
    (hin : inputs.size = 64) (hrow : row.size = 64) :
    ∀ v < 27, ∀ {st : MachineState}, st.pc = Host.addrOf (k + b18Offset) →
      WordHead a m t p sl gamma value iw slots inputs (wordPrefix gamma iw slots row v) v st.data →
      Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + Check.entryOff) ∧
        Fixed a m t p sl gamma value iw slots inputs u.data ∧ Check.Ready m gamma value u.data ∧
        EWsAt u.data.dmem (comRowA m) (addInputWindows gamma iw slots row).toList) st := by
  intro v hv
  induction eq : 27 - v generalizing v with
  | zero => omega
  | succ n ih =>
    intro st hpc H
    refine (word_step hp h hmul hkmul hiw hs hin hrow hv hpc H).bind fun u ⟨hpU, D⟩ ↦
      (restore hp h hiw hs hin hv hpU D).bind fun w hh ↦ ?_
    rcases hh with ⟨hpW, hnext, W⟩ | ⟨hpW, he, F, R, hrow⟩
    · exact ih (v + 1) hnext (by omega) hpW W
    · refine .done _ ⟨hpW, F, R, ?_⟩
      rw [he] at hrow
      exact hrow

/-- Accumulate all input windows and hand the two complete rows to the final dot-product check. -/
theorem windows_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hkmul : KmulSpec) (hs : slots.size = 64) (hin : inputs.size = 64) (hrow : row.size = 64)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b18Offset))
    (H : WinAt a m t p sl gamma value iw slots inputs row st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + Check.entryOff) ∧
      Fixed a m t p sl gamma value iw slots inputs u.data ∧ Check.Ready m gamma value u.data ∧
      EWsAt u.data.dmem (comRowA m) (addInputWindows gamma iw slots row).toList) st := by
  have hiw : iw.size = 27 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact loop hp h hmul hkmul hiw hs hin hrow 0 (by native_decide) hpc
    ⟨⟨H.body, H.data, H.w56, H.w64, H.w72, H.w88, H.w112, H.iw, H.slots, H.inputRow⟩,
      congrArg UInt64.toBitVec H.x9, H.x22, H.row⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
