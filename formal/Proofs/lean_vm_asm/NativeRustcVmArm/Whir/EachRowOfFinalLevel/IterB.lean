module

public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Basic
public import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf.Names
public import Bridge.NativeRustcVmArm.Code.Vm.LanesOf.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRow.Names

namespace NativeRustcVmArm.Whir.EachRowOfFinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EachRowOfFinalLevel NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt EWsAt EWAt InAny)
open NativeRustcVm.Transcript (off off_add off_off off_zero RowsAt rowsBytes queryCap maxLeafWords)
open NativeRustcVm.Whir (lanesBytes laneCap)
open EachRow (frameMatch frameEnv frameWf frameMatch_arg frameWf_arg localIn argIn)

public section

variable [Host] {k : Nat} {m d : MachineData} {a : Region} {q : BitVec 64}
variable {rows : RowsW} {mu j : Nat} {query : UInt64} {ws : Array UInt64} {Q : MachineState → Prop}

private theorem fold (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hfold : Spec (label NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (h : Live m j query d) (hc : d.regs.X0.toNat = (lanesOf (idx m) ws).size)
    (hlen : (lanesOf (idx m) ws).size ≤ laneCap)
    (hlanes : EWsAt d.dmem (loc m 552) (lanesOf (idx m) ws).toList)
    (cont : ∀ d', Live m j query d' → EWAt d'.dmem (loc m 2088) (foldRow (lanesOf (idx m) ws) (al m)) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  let E := frameEnv m d frameBytes
  have hwf := frameWf h.fr pre.1.1 stackFrame
  have hm := frameMatch h.fr pre.1.1 stackFrame rfl
  refine exec_then (b6_in_code.trans hp.1 (by native_decide)) run_b6 hwf hm fun s hm' pc ↦ ?_
  have hh := h.block hm hm' hwf rfl (by native_decide) rfl
  have e0 : s.data.regs.X0.toBitVec = loc m 2088 := hm'.regs .X0 (.ptr 0 2088) rfl
  have e1 : s.data.regs.X1.toBitVec = loc m 552 := hm'.regs .X1 (.ptr 0 552) rfl
  have e2 : s.data.regs.X2.toNat = (lanesOf (idx m) ws).size :=
    (congrArg BitVec.toNat (hm'.regs .X2 (.reg .X0) rfl)).trans hc
  have l3 : E.load 0 16 8 = m.regs.X4.toBitVec := load_word (wordSpill h.spill 1 (by native_decide))
  have l4 : E.load 0 24 8 = m.regs.X5.toBitVec := load_word (wordSpill h.spill 2 (by native_decide))
  have e3 : s.data.regs.X3.toBitVec = m.regs.X4.toBitVec := (hm'.regs .X3 (.load 0 16 8) rfl).trans l3
  have e4 : s.data.regs.X4 = m.regs.X5 := UInt64.toBitVec_inj.mp ((hm'.regs .X4 (.load 0 24 8) rfl).trans l4)
  have e3' : s.data.regs.X3 = m.regs.X4 := UInt64.toBitVec_inj.mp e3
  have ha := pre.1.2.2.2.2.2.2.1
  have hs : FoldRowPre s.data := by
    rw [FoldRowPre, e0, e1, e2, e3, e4]
    exact ⟨hh.fr.stackOk pre.1.1 rfl stackFold, localIn hh.fr pre.1.1 (by native_decide) stackFold rfl,
      localIn hh.fr pre.1.1 (by native_decide) stackFold rfl, argIn hh.fr pre.1.1 ha stackFold,
      apartLoc pre ha (by decide : 552 + lanesBytes ≤ 2496), hlen⟩
  refine call_then pc hfold hs fun t tp hpost ↦ ?_
  obtain ⟨hw, hchanges, hsave⟩ := hpost
  have hc' : ChangesIn s.data t.data foldRowStack [⟨loc m 2088, 24⟩, ⟨loc m 552, lanesBytes⟩] := by
    simpa only [e0, e1] using hchanges
  have ht := hh.call pre stackFold hc' (fun p hw ↦ by
    obtain ⟨R, hr, hp⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact scratchSub pre (o := 2088) (l := 24) (by native_decide) (by native_decide) hp
    · exact scratchSub pre (o := 552) (l := lanesBytes) (by native_decide) (by native_decide) hp) hsave
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf rfl
  have hl : ewSlice s.data (loc m 552) (lanesOf (idx m) ws).size = lanesOf (idx m) ws := by
    unfold ewSlice
    have hr := NativeRustcVm.ewsOf_of_ewsAt hlanes
    rw [Array.length_toList] at hr
    rw [hd, hr, Array.toArray_toList]
  have hres : EWAt t.data.dmem (loc m 2088) (foldRow (lanesOf (idx m) ws) (al m)) := by
    simpa only [e0, e1, e2, e3', e4, hl, alphasEq hh.fr pre] using hw
  exact atPC tp (cont _ ht hres)

/-- Read the lane count from `lanes_of`, then pass exactly that many lanes to `fold_row`. -/
theorem lanesStep (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hlanes : Spec (label NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost)
    (hfold : Spec (label NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost)
    (h : Live m j query d) (hc : d.regs.X1.toNat = ws.size) (hsize : ws.size ≤ maxLeafWords)
    (hw : WordsAt d.dmem (loc m 40) ws.toList)
    (cont : ∀ d', Live m j query d' → EWAt d'.dmem (loc m 2088) (foldRow (lanesOf (idx m) ws) (al m)) →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b5Offset)⟩ := by
  let E := frameEnv m d frameBytes
  have hwf := frameWf h.fr pre.1.1 stackFrame
  have hm := frameMatch h.fr pre.1.1 stackFrame rfl
  refine exec_then (b5_in_code.trans hp.1 (by native_decide)) run_b5 hwf hm fun s hm' pc ↦ ?_
  have hh := h.block hm hm' hwf rfl (by native_decide) rfl
  have l0 : E.load 0 8 8 = m.regs.X0.toBitVec := load_word (wordSpill h.spill 0 (by native_decide))
  have e0 : s.data.regs.X0.toNat = idx m := congrArg BitVec.toNat ((hm'.regs .X0 (.load 0 8 8) rfl).trans l0)
  have e1 : s.data.regs.X1.toBitVec = loc m 40 := hm'.regs .X1 (.ptr 0 40) rfl
  have e2 : s.data.regs.X2.toNat = ws.size := (congrArg BitVec.toNat (hm'.regs .X2 (.reg .X1) rfl)).trans hc
  have e3 : s.data.regs.X3.toBitVec = loc m 552 := hm'.regs .X3 (.ptr 0 552) rfl
  have hlen : 8 * ws.size ≤ 512 := by change ws.size ≤ 64 at hsize; omega
  have hp0 : LanesOfPre s.data := by
    rw [LanesOfPre, e1, e2, e3]
    refine ⟨hsize, localIn hh.fr pre.1.1 (by omega : 40 + 8 * ws.size ≤ 2496) stackLanes rfl,
      localIn hh.fr pre.1.1 (by decide : 552 + lanesBytes ≤ 2496) stackLanes rfl, ?_⟩
    have hF : (fb m).toNat + 2496 ≤ 2 ^ 64 := (frame_ok pre.1.1 stackFrame).2.1
    right
    rw [NativeRustcVm.Transcript.toNat_off (by omega), NativeRustcVm.Transcript.toNat_off (by omega)]
    omega
  refine call_then pc hlanes hp0 fun t tp hpost ↦ ?_
  obtain ⟨hcount, hlanes, hchanges, hs⟩ := hpost
  have hsame : ChangesIn s.data t.data lanesOfStack [⟨loc m 552, lanesBytes⟩] := by simpa only [e3] using hchanges
  have ht := hh.call pre stackLanes hsame (scratchRegion pre (by native_decide) (by native_decide)) hs
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf rfl
  have hws : wordSlice s.data (loc m 40) ws.size = ws := by
    unfold wordSlice
    have hr := NativeRustcVm.wordsOf_of_wordsAt hw
    rw [Array.length_toList] at hr
    rw [hd, hr, Array.toArray_toList]
  rw [e0, e1, e2, hws] at hcount
  rw [e0, e1, e2, e3, hws] at hlanes
  have hcap : (lanesOf (idx m) ws).size ≤ laneCap := (EachRow.lanesOf_size_le _ _).trans hsize
  exact atPC tp (fold hp pre hfold ht hcount hcap hlanes cont)

/-- Fetch the actual authenticated row for the indexed query, or take the failure edge. -/
theorem leafStep (hp : Placed code k) (pre : EachRowFinalPre a q rows mu m)
    (hleaf : Spec (label NativeRustcVmArm.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows))
    (h : Stable m d) (hj : j < (qs m).size) (hsrc : d.regs.X22.toBitVec = qp m j)
    (hrem : d.regs.X20.toBitVec = remain m j)
    (no : ∀ d', Live m j (qs m)[j] d' → rows.leaf (qs m)[j] = none →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b13Offset)⟩)
    (ok : ∀ d' ws, Live m j (qs m)[j] d' → rows.leaf (qs m)[j] = some ws →
      d'.regs.X1.toNat = ws.size → ws.size ≤ maxLeafWords → WordsAt d'.dmem (loc m 40) ws.toList →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  let E := frameEnv m d frameBytes [(qp m j, 8)]
  have hj' : j < m.regs.X2.toNat := by simpa using hj
  have hqin : WhirIn m (qp m j) 8 N := WhirIn.sub (o := 8 * j) (n := 8)
    pre.1.2.2.2.2.2.1 (by omega)
  have hwf : E.WF := frameWf_arg h.fr pre.1.1 stackFrame hqin
  have hm : Match E queryS d := frameMatch_arg h.fr pre.1.1 stackFrame rfl (by
    change d.regs.X22.toBitVec = qp m j + 0#64; rwa [BitVec.add_zero])
  refine exec_then (b3_in_code.trans hp.1 (by native_decide)) run_b3 hwf hm fun s hm' pc ↦ ?_
  have hf := h.fr.of_regs hm hm' hwf rfl (by native_decide) rfl
  have hd : s.data.dmem = d.dmem := hm'.dmem_eq hwf rfl
  have hspill : Spills m s.data := fun i hi ↦ by rw [hd]; exact h.spill i hi
  have hS : Stable m s.data := ⟨hf, hspill,
    (hm'.regs .X27 (.reg .X27) rfl).trans h.tab, (hm'.regs .X26 (.reg .X26) rfl).trans h.coeff,
    (UInt64.toBitVec_inj.mp (hm'.regs .X25 (.reg .X25) rfl)).trans h.len,
    (UInt64.toBitVec_inj.mp (hm'.regs .X19 (.reg .X19) rfl)).trans h.eight,
    (hm'.regs .X29 (.reg .X29) rfl).trans h.what⟩
  have lq : E.load 1 0 8 = (qs m)[j].toBitVec := by
    rw [load8_eq, show E.base 1 = qp m j from rfl, BitVec.add_zero]
    exact congrArg UInt64.toBitVec (queryAt h.fr pre hj)
  have lr : E.load 0 32 8 = m.regs.X3.toBitVec := load_word (wordSpill h.spill 3 (by native_decide))
  have e0 : s.data.regs.X0.toBitVec = m.regs.X3.toBitVec := (hm'.regs .X0 (.load 0 32 8) rfl).trans lr
  have e1 : s.data.regs.X1 = (qs m)[j] := UInt64.toBitVec_inj.mp ((hm'.regs .X1 (.load 1 0 8) rfl).trans lq)
  have e2 : s.data.regs.X2.toBitVec = loc m 40 := hm'.regs .X2 (.ptr 0 40) rfl
  have e22 : s.data.regs.X22.toBitVec = qp m (j + 1) := by
    have hs : s.data.regs.X22.toBitVec = off (qp m j) 8 := hm'.regs .X22 (.ptr 1 8) rfl
    simpa only [qp, off_off, Nat.mul_add, Nat.mul_one] using hs
  have hh : Live m j (qs m)[j] s.data := ⟨hS,
    UInt64.toBitVec_inj.mp ((hm'.regs .X24 (.load 1 0 8) rfl).trans lq), e22,
    (hm'.regs .X20 (.reg .X20) rfl).trans hrem⟩
  have hr := pre.1.2.2.1
  have ha := pre.1.2.2.2.1
  have hq := pre.1.2.2.2.2.1
  have hout := localIn hf pre.1.1 (o := 40) (n := 512) (by native_decide) stackLeaf rfl
  have hp0 : RowsLeafPre a q rows s.data := by
    rw [RowsLeafPre, e0, e2]
    exact ⟨hf.stackOk pre.1.1 rfl stackLeaf, rowsAt hf pre, hr.1.2, hq.1.2, ha.1.2,
      hout.1.1, hout.1.2, apartLoc pre hr (by decide : 40 + 512 ≤ 2496),
      apartLoc pre ha (by decide : 40 + 512 ≤ 2496), apartLoc pre hq (by decide : 40 + 512 ≤ 2496)⟩
  refine call_then pc hleaf hp0 fun t tp hpost ↦ ?_
  obtain ⟨ht, hread, hchanges, hsave⟩ := hpost
  have hc : ChangesIn s.data t.data rowsLeafStack [⟨loc m 40, 512⟩] := by
    intro p hp
    refine hchanges p fun hc ↦ hp (.inl ⟨⟨loc m 40, 512⟩, by simp, ?_⟩)
    rw [e2] at hc
    exact hc
  have hT := hh.call pre stackLeaf hc (scratchRegion pre (by native_decide) (by native_decide)) hsave
  refine exec_at (b4_in_code.trans hp.1 (by native_decide)) run_b4 (Env.wf_nil t.data) tp (match_nil t.data) fun u hu up ↦ ?_
  have hU := hT.block (match_nil t.data) hu (Env.wf_nil t.data) rfl (by native_decide) rfl
  rw [e1] at ht hread
  simp only [PcOk] at up
  sym_simp at up
  change u.pc = (if !(t.data.regs.X0.toBitVec == 1#64) then Labels.label label_7
    else Host.addrOf (k + b4Offset + b4.length)) at up
  cases hl : rows.leaf (qs m)[j] with
  | none =>
    rw [ht] at up
    have hb : u.pc = Labels.label label_7 := by simpa [hl, okWord] using up
    exact atPC (hb.trans (hp.label label_7_at)) (no _ hU hl)
  | some ws =>
    have hn' : k + b4Offset + b4.length = k + b5Offset := by rw [Nat.add_assoc]; rfl
    rw [ht] at up
    have hb : u.pc = Host.addrOf (k + b5Offset) := by simpa [hl, okWord, hn'] using up
    obtain ⟨hl1, hl2⟩ := hread ws hl
    have hsize : ws.size ≤ maxLeafWords := by rw [EachRow.leaf_size hl]; exact (rowsAt hf pre).width_le
    have he := (congrArg BitVec.toNat (hu.regs .X1 (.reg .X1) rfl)).trans hl1
    have hd := hu.dmem_eq (Env.wf_nil t.data) rfl
    rw [e2] at hl2
    exact atPC hb (ok _ ws hU hl he hsize (hd.symm ▸ hl2))

end

end NativeRustcVmArm.Whir.EachRowOfFinalLevel
