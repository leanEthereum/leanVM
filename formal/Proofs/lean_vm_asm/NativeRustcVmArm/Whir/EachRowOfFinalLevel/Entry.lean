module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Basic
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel NativeVm.Model
open NativeRustcVm (Region WordAt wordOf)
open NativeRustcVm.Transcript (off off_add off_zero)
open EachRow (frameEnv frameWf_arg frameMatch_arg localIn callRegion)

public section

variable [Host] {k : Nat} {m d : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW} {mu : Nat}
variable {Q : MachineState → Prop}

omit [Host] in
private theorem afterSetup : b1Offset + b1.length = b2Offset := by native_decide

private theorem setup (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m) (hf : Fr m d)
    (hsp : Spills m d) (he : d.regs.X25.toBitVec = m.regs.X6.toBitVec)
    (hq : d.regs.X22.toBitVec = m.regs.X1.toBitVec) (hn : d.regs.X24 = m.regs.X2)
    (cont : ∀ d', Inv m rows mu 0 d' → Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b1Offset)⟩ := by
  let E := frameEnv m d frameBytes [(m.regs.X6.toBitVec, 24)]
  have heIn : WhirIn m m.regs.X6.toBitVec 24 N := pre.1.2.2.2.2.2.2.2
  have hwf : E.WF := frameWf_arg hf pre.1.1 stackFrame heIn
  have hm : Match E setupS d := frameMatch_arg hf pre.1.1 stackFrame rfl (by
    change d.regs.X25.toBitVec = m.regs.X6.toBitVec + 0#64
    rwa [BitVec.add_zero])
  refine exec_then (b1_in_code.trans hp.1 (by native_decide)) run_b1 hwf hm fun s hm' pc ↦ ?_
  have hW : ∀ w ∈ (after b1 setupS).mem, w.r = 0 ∧ 552 ≤ w.off ∧ w.off + w.n ≤ 2088 := by
    native_decide
  have hW' := after_eq run_b1 ▸ hW
  have hs : Fr m s.data := hf.of_block hm hm' hwf rfl (by native_decide) (r := 0) rfl
    (by decide : 2088 ≤ frameBytes) (fun w h ↦ ⟨(hW' w h).1, (hW' w h).2.2⟩)
    (fun p hh ↦ .inr (inRange_frame (show InRange (fb m) 2496 p from
      Nat.lt_trans hh (by decide : 2088 < 2496)) stackFrame pre.1.1.2.1))
    (fun p hp i hi ↦ by
      simpa only [BitVec.add_zero, stackBelow] using not_inRange_slot pre.1.1 stackFrame
        (o := 0) (n := 2088) (by native_decide) (slots_hi p hp).2 hi
        (.inl (Nat.le_trans (by native_decide) (slots_hi p hp).1)))
  have hz : Spills m s.data := by
    intro i hi
    have hi' : i < 32 := by rw [NativeRustcVm.length_wordsBytes] at hi; exact hi
    rw [off_add, Whir.Match.keep hm' hwf (r := 0) (o := 8) (len := 32) rfl (by native_decide)
      (fun w hw ↦ ⟨(hW' w hw).1, .inr (Nat.le_trans (by native_decide) (hW' w hw).2.1)⟩) i hi', ← addr_add]
    exact hsp i hi
  have lenRead : ∀ i, i < 3 → E.load 1 (8 * i) 8 = (eachRowEnv m i).toBitVec := by
    intro i hi
    rw [load8_eq]
    apply congrArg UInt64.toBitVec
    change wordOf d.dmem (off m.regs.X6.toBitVec (8 * i)) = wordOf m.dmem (off m.regs.X6.toBitVec (8 * i))
    exact NativeRustcVm.wordOf_congr fun j hj ↦ by rw [off_add]; exact argEq hf pre heIn _ (by omega)
  have h8 := hm'.regs .X8 _ rfl
  have h27 := hm'.regs .X27 (.load 1 0 8) rfl
  have h26 := hm'.regs .X26 (.load 1 8 8) rfl
  have h25 := hm'.regs .X25 (.load 1 16 8) rfl
  sym_simp at h8 h27 h26 h25
  have hl : evalUBFM (w := .W64) d.regs.X24.toBitVec 61 60 = BitVec.ofNat 64 (8 * d.regs.X24.toNat) := by
    simpa only [UnOp.apply, low_W64, ext_W64, UInt64.toNat_toBitVec] using EachRow.lsl3 d.regs.X24.toBitVec
  change s.data.regs.X8.toBitVec = evalUBFM (w := .W64) d.regs.X24.toBitVec 61 60 at h8
  rw [hl, hn] at h8
  have h29 : s.data.regs.X29.toBitVec = loc m 2120 := hm'.regs .X29 (.ptr 0 2120) rfl
  have h19 : s.data.regs.X19 = 8 := UInt64.toBitVec_inj.mp (hm'.regs .X19 (.lit 8) rfl)
  have h22 : s.data.regs.X22.toBitVec = qp m 0 := by
    rw [qp, Nat.mul_zero, off_zero, ← hq]
    exact hm'.regs .X22 (.reg .X22) rfl
  have hR : s.data.regs.X8.toBitVec = remain m 0 := by simpa only [remain, Nat.sub_zero] using h8
  have hn' : k + b1Offset + b1.length = k + b2Offset := by rw [Nat.add_assoc, afterSetup]
  have hsPc : s.pc = Host.addrOf (k + b2Offset) := pc.trans (congrArg Host.addrOf hn')
  obtain ⟨d', pc'⟩ := s
  cases hsPc
  refine cont d' ⟨⟨hs, hz, h27.trans (lenRead 0 (by native_decide)), h26.trans (lenRead 1 (by native_decide)),
    UInt64.toBitVec_inj.mp (h25.trans (lenRead 2 (by native_decide))), h19, h29⟩, h22, hR, by omega, ?_⟩
  intro i hi he'
  omega

private theorem b0_spills {S : SState} {s : MachineData}
    (hm : Match (Env.ofMachine m [(fb m, frameBytes)]) S s)
    (hS : after b0 entryS = S) : Spills m s := by
  apply NativeRustcVm.wordsAt_iff.mpr
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
  obtain rfl | rfl | rfl | rfl := h <;> rw [off_add] <;> rw [← hS] at hm
  · exact Whir.Match.wordAt_write hm (r := 0) (o := 8) (sz := frameBytes) rfl (by native_decide)
      (v := .reg .X0) (by native_decide)
  · exact Whir.Match.wordAt_write hm (r := 0) (o := 16) (sz := frameBytes) rfl (by native_decide)
      (v := .reg .X4) (by native_decide)
  · exact Whir.Match.wordAt_write hm (r := 0) (o := 24) (sz := frameBytes) rfl (by native_decide)
      (v := .reg .X5) (by native_decide)
  · exact Whir.Match.wordAt_write hm (r := 0) (o := 32) (sz := frameBytes) rfl (by native_decide)
      (v := .reg .X3) (by native_decide)

/-- The prologue zeros its leaf/lane scratch and reads the iterator's closure. -/
theorem entry (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hmemset : Spec (label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (cont : ∀ d, Inv m rows mu 0 d → Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let E := Env.ofMachine m [(fb m, frameBytes)]
  have hs := pre.1.1
  have hF := frame_ok hs stackFrame
  have hwf : E.WF := wf_one hF.1 hF.2.1
  have hm : Match E entryS m := match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs stackFrame rfl, trivial⟩
    (by change m.regs.SP.toBitVec = m.regs.SP.toBitVec - 2496#64 + 2496#64; rw [BitVec.sub_add_cancel])
    trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by native_decide)) run_b0 hwf hm fun s hm' pc ↦ ?_
  have hf : Fr m s.data := Frame.of_entry hs stackFrame hwf hm' rfl
    (by native_decide) (by native_decide) (by native_decide)
  have ha : s.data.regs.X0.toBitVec = loc m 40 := hm'.regs .X0 (.ptr 0 40) rfl
  have hn : s.data.regs.X2.toNat = 512 := congrArg BitVec.toNat (hm'.regs .X2 (.lit 512) rfl)
  have hp0 : MemsetPre s.data := by
    rw [MemsetPre, ha, hn]
    exact (localIn hf hs (o := 40) (n := 512) (N' := 0) (by native_decide) stackFrame rfl).1
  refine call_then pc hmemset hp0 fun t tp hpost ↦ ?_
  have hsout : ChangesIn s.data t.data 0 [⟨loc m 40, 512⟩] := by
    intro p hp
    refine hpost.2.2.1 p fun hh ↦ hp (.inl ⟨⟨loc m 40, 512⟩, by simp, ?_⟩)
    rwa [← ha, ← hn]
  have hft := callRegion hf hs stackFrame (by decide : 40 + 512 ≤ frameBytes)
    (fun p hp ↦ ⟨Nat.le_trans (by native_decide) (slots_hi p hp).1, (slots_hi p hp).2⟩) hsout hpost.2.2.2
  have hwords := b0_spills hm' (after_eq run_b0)
  have hw : Spills m t.data := hf.bytes_call_out hs stackFrame (o := 40) (n := 512) (o' := 8)
    (by rw [NativeRustcVm.length_wordsBytes]; change 40 ≤ 2496; native_decide)
    (.inl (by rw [NativeRustcVm.length_wordsBytes]; exact Nat.le_refl 40)) (by native_decide) hsout hwords
  have h22 : t.data.regs.X22.toBitVec = m.regs.X1.toBitVec :=
    (congrArg UInt64.toBitVec (hpost.2.2.2.1 .X22 rfl)).trans (hm'.regs .X22 (.reg .X1) rfl)
  have h25 : t.data.regs.X25.toBitVec = m.regs.X6.toBitVec :=
    (congrArg UInt64.toBitVec (hpost.2.2.2.1 .X25 rfl)).trans (hm'.regs .X25 (.reg .X6) rfl)
  have h24 : t.data.regs.X24 = m.regs.X2 :=
    (hpost.2.2.2.1 .X24 rfl).trans (UInt64.toBitVec_inj.mp (hm'.regs .X24 (.reg .X2) rfl))
  obtain ⟨d, p⟩ := t
  have hpc : p = Host.addrOf (k + b1Offset) := tp
  cases hpc
  exact setup hp pre hft hw h25 h22 h24 cont

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
