module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.IterD
public import NativeRustcVmArm.Whir.EachRowOfNextLevel.IterB

/-! The continuing row iterator either rejects the first missing leaf or returns the batched
fold of all rows in query order. Each turn accumulates its row using the current power, then
advances that power. -/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.EachRowOfNextLevel
open NativeRustcVm (Region EWAt)

public section

variable [Host] {k : Nat} {m0 d : MachineData} {rows : RowsW}

private theorem epilogue (hp : Placed code k) (hs : StackOk m0 N) (f : FR m0 d)
    (tag : d.regs.X0 = okWord ((qsOf m0).mapM rows.leaf).isSome)
    (value : ∀ ws, (qsOf m0).mapM rows.leaf = some ws →
      EWAt d.dmem (bat m0) (batchedOf m0.regs.X0.toNat (alphasOf m0) ws (lambdaOf m0))) :
    Eventually (step1 Host.exe) (Done rows m0) (atBlock k b12Offset d) := by
  have hw := EachRow.frameWf f hs frame_le
  have hm := frameMatch hs f
  refine exec_then (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b12 hw hm fun st he hpc ↦ ?_
  obtain ⟨hsv, lr⟩ := f.ret he hw (by simp [keptSlots, slots]) (by decide +kernel)
  have mem : st.data.dmem = d.dmem := he.dmem_eq hw rfl
  have ht := UInt64.toBitVec_inj.mp (he.regs .X0 (.reg .X0) rfl)
  have hret : st.pc = retOf m0 := by
    change st.pc = retOf st.data at hpc
    simpa only [retOf, lr] using hpc
  have hc : ChangesIn m0 st.data N (outs m0) := fun p hp' ↦
    (congrArg (fun dm : DataMem ↦ dm.get? p) mem).trans (f.same p hp')
  exact .done _ ⟨hret, ht.trans tag, fun ws hws ↦ mem ▸ value ws hws, hc, hsv⟩

private theorem accept (hp : Placed code k) (hs : StackOk m0 N) (f : FR m0 d) {b w : EW}
    (hbat : EWAt d.dmem (bat m0) b) (hmodel : remaining rows m0 0 (0, 1) = some (b, w)) :
    Eventually (step1 Host.exe) (Done rows m0) (atBlock k b10Offset d) := by
  have hw := emptyWf d
  have hm := regsMatch d
  refine exec_then (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b10 hw hm fun st he hpc ↦ ?_
  have hpc' : st.pc = Host.addrOf (k + b12Offset) :=
    (show st.pc = Kraken.Labels.label! label_6 from hpc).trans (hp.label (j := b12Offset) label_6_at)
  rw [← atBlock_eq hpc']
  have f' : FR m0 st.data := f.of_regs hm he hw rfl (by decide +kernel) rfl
  have hx : st.data.regs.X0 = 1 := UInt64.toBitVec_inj.mp (he.regs .X0 (.lit 1) rfl)
  have ht := (remaining_tag (m := m0) (rows := rows)).symm
  rw [hmodel] at ht
  refine epilogue hp hs f' (hx.trans (by rw [ht]; rfl)) fun ws hws ↦ ?_
  have hm' := he.dmem_eq hw (by rfl)
  rw [hm', ← remaining_value hmodel hws]
  exact hbat

private theorem reject (hp : Placed code k) (hs : StackOk m0 N) (f : FR m0 d)
    (hmodel : remaining rows m0 0 (0, 1) = none) :
    Eventually (step1 Host.exe) (Done rows m0) (atBlock k b11Offset d) := by
  have hw := emptyWf d
  have hm := regsMatch d
  refine exec_then (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b11 hw hm fun st he hpc ↦ ?_
  have hpc' : st.pc = Host.addrOf (k + b12Offset) := by simpa only [PcOk, Nat.add_assoc, b11_next] using hpc
  rw [← atBlock_eq hpc']
  have f' : FR m0 st.data := f.of_regs hm he hw rfl (by decide +kernel) rfl
  have hx : st.data.regs.X0 = 0 := UInt64.toBitVec_inj.mp (he.regs .X0 (.lit 0) rfl)
  have ht := (remaining_tag (m := m0) (rows := rows)).symm
  rw [hmodel] at ht
  refine epilogue hp hs f' (hx.trans (by rw [ht]; rfl)) fun ws hws ↦ ?_
  rw [hws] at ht
  cases ht

/-- `each_row` with the continuing level's closure implements the authenticated row fold. -/
theorem eachRowNext_spec (hp : Placed code k)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hlanes : lanesSpec) (hfold : foldSpec) (hmul : mulSpec)
    (a : Region) (q : BitVec 64) (rows : RowsW) (hleaf : leafSpec a q rows) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel) (EachRowNextPre a q rows)
      (EachRowNextPost rows) := by
  intro m0 hpre
  have h := ctx hpre
  rw [show Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  have loop : ∀ fuel j st b w, nr m0 - j = fuel → Inv rows m0 j st b w →
      Eventually (step1 Host.exe) (Done rows m0) (atBlock k b3Offset st) := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind n ih =>
      intro j st b w hf hi
      refine openRow hp hleaf h hi (fun _ f he ↦ reject hp h.stk f he) fun _ ws r hlen hlim hws hmodel ↦ ?_
      refine lanesOpened hp hlanes h r hlen hlim hws fun _ r hl lanes ↦ ?_
      refine foldLanes (ws := ws) hp hfold h r hlim hl lanes fun _ r hf' ↦ ?_
      refine rowProduct hp hmul h r hf' fun _ r hproduct x19 x20 x23 ↦ ?_
      refine addAndAdvance hp hmul h r hproduct x19 x20 x23 fun _ r hpow ↦ ?_
      refine finishRow hp h hi.lt r hpow hmodel (fun _ f hb he ↦ accept hp h.stk f hb he) fun st' hi' ↦ ?_
      exact ih (nr m0 - (j + 1)) (by have := hi.lt; omega) (j + 1) st' _ _ rfl hi'
  refine enter hp hmemset h (fun st f acc hn ↦ ?_) (fun st hi ↦ loop _ 0 st 0 1 rfl hi)
  have hm : remaining rows m0 0 (0, 1) = some (0, 1) := remaining_end 0 (by rw [qs_size]; exact Nat.le_of_eq hn) _
  exact accept hp h.stk f acc.batAt hm

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
