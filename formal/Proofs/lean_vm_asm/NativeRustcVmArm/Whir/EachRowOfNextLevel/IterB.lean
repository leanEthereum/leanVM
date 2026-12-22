module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.IterA
public import Bridge.NativeRustcVmArm.Code.Vm.LanesOf
public import Bridge.NativeRustcVmArm.Code.Vm.FoldRow

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript
open NativeRustcVm.Whir (lanesBytes)
open NativeRustcVmArm.Vm.EachRowOfNextLevel NativeVm.Model
open NativeRustcVm (Region EWAt EWsAt WordsAt wordsOf_of_wordsAt ewsOf_of_ewsAt ewsOf_congr)

public section

variable [Host] {k j : Nat} {m0 d : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW}

abbrev lanesSpec := Spec (Labels.label NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost
abbrev foldSpec := Spec (Labels.label NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost

/-- Pass exactly the opened row's word count to `lanes_of`. -/
theorem lanesOpened (hp : Placed code k) (hlanes : lanesSpec) (h : Ctx a q rows m0)
    {b w : EW} {ws : Array UInt64} (hI : Ready m0 d j b w) (hn : d.regs.X1.toNat = ws.size)
    (hlim : ws.size ≤ maxLeafWords) (hwords : WordsAt d.dmem (leafAddr m0) ws.toList) {R : MachineState → Prop}
    (next : ∀ st, Ready m0 st j b w → st.regs.X0.toNat = (lanesOf m0.regs.X0.toNat ws).size →
      EWsAt st.dmem (laneAddr m0) (lanesOf m0.regs.X0.toNat ws).toList →
      Eventually (step1 Host.exe) R (atBlock k b6Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b5Offset d) := by
  have hw0 := EachRow.frameWf hI.frame h.stk frame_le
  have hm0 := frameMatch h.stk hI.frame
  refine exec_then (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b5 hw0 hm0 fun s1 hm1 pc1 ↦ ?_
  have f1 : FR m0 s1.data := hI.frame.of_regs hm0 hm1 hw0 rfl (by native_decide) rfl
  have mem1 : s1.data.dmem = d.dmem := hm1.dmem_eq hw0 rfl
  have x0 : s1.data.regs.X0 = m0.regs.X0 := UInt64.toBitVec_inj.mp ((hm1.regs .X0 (.load 0 16 8) rfl).trans
    (slot_load (env := envAt m0 d) (r := 0) hI.frame.frame (.head _)))
  have x1 : s1.data.regs.X1.toBitVec = leafAddr m0 := hm1.regs .X1 (.ptr 0 40) rfl
  have x2 : s1.data.regs.X2.toNat = ws.size := (congrArg BitVec.toNat (hm1.regs .X2 (.reg .X1) rfl)).trans hn
  have x3 : s1.data.regs.X3.toBitVec = laneAddr m0 := hm1.regs .X3 (.ptr 0 552) rfl
  have hpre : LanesOfPre s1.data := by
    change s1.data.regs.X2.toNat ≤ maxLeafWords ∧ WhirIn _ s1.data.regs.X1.toBitVec (8 * s1.data.regs.X2.toNat) 0 ∧
      WhirIn _ s1.data.regs.X3.toBitVec lanesBytes 0 ∧ Apart s1.data.regs.X3.toBitVec lanesBytes s1.data.regs.X1.toBitVec (8 * s1.data.regs.X2.toNat)
    rw [x1, x2, x3]
    have hb : 40 + 8 * ws.size ≤ F := by change ws.size ≤ 64 at hlim; change 40 + 8 * ws.size ≤ 2240; omega
    refine ⟨hlim, EachRow.localIn f1 h.stk hb frame_le (by native_decide), EachRow.localIn f1 h.stk (by native_decide) frame_le (by native_decide), .inr ?_⟩
    have hf : (fb m0).toNat + 2240 ≤ 2 ^ 64 := frame_nw h.stk
    rw [toNat_off (by omega), toNat_off (by omega)]
    change ws.size ≤ 64 at hlim
    omega
  have hls : wordSlice s1.data s1.data.regs.X1.toBitVec s1.data.regs.X2.toNat = ws := by
    rw [x1, x2]
    change (NativeRustcVm.wordsOf s1.data.dmem (leafAddr m0) ws.size).toArray = ws
    rw [mem1, ← Array.length_toList (xs := ws), wordsOf_of_wordsAt hwords, Array.toArray_toList]
  refine call_then pc1 hlanes hpre fun ⟨d2, pc2⟩ hpc2 ⟨len, vals, hc, hsv⟩ ↦ ?_
  simp only at hpc2
  subst pc2
  rw [x0, hls] at len vals
  rw [x3] at hc vals
  obtain ⟨f2, mem2⟩ := callTemp (o := 552) (n := lanesBytes) (s := lanesOfStack) h.stk f1 (by native_decide)
    (by native_decide) (by native_decide) hc hsv
  have c1 := hI.cur.block hm0 hm1 (by native_decide)
  have c2 := c1.call hsv
  have a2 : Acc m0 d2 b w := (show Acc m0 s1.data b w from ⟨mem1 ▸ hI.acc.batAt, mem1 ▸ hI.acc.powAt⟩).keepStack h mem2
  change Eventually (step1 Host.exe) R ⟨d2, Host.addrOf (k + (b5Offset + b5.length))⟩
  rw [b5_next]
  exact next _ ⟨f2, c2, a2⟩ len vals

/-- Use the lane count returned by `lanes_of`, not the original word count. The mutable lanes
and the folded result occupy distinct frame regions. -/
theorem foldLanes (hp : Placed code k) (hfold : foldSpec) (h : Ctx a q rows m0)
    {b w : EW} {ws : Array UInt64} (hI : Ready m0 d j b w) (hlim : ws.size ≤ maxLeafWords)
    (len : d.regs.X0.toNat = (lanesOf m0.regs.X0.toNat ws).size)
    (vals : EWsAt d.dmem (laneAddr m0) (lanesOf m0.regs.X0.toNat ws).toList) {R : MachineState → Prop}
    (next : ∀ st, Ready m0 st j b w → EWAt st.dmem (foldAddr m0) (folded m0 ws) →
      Eventually (step1 Host.exe) R (atBlock k b7Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b6Offset d) := by
  let lanes := lanesOf m0.regs.X0.toNat ws
  have f2 := hI.frame
  have c2 := hI.cur
  have a2 := hI.acc
  have hw2 := EachRow.frameWf f2 h.stk frame_le
  have hm2 := frameMatch h.stk f2
  refine exec_then (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b6 hw2 hm2 fun s3 hm3 pc3 ↦ ?_
  have f3 : FR m0 s3.data := f2.of_regs hm2 hm3 hw2 rfl (by native_decide) rfl
  have mem3 : s3.data.dmem = d.dmem := hm3.dmem_eq hw2 rfl
  have y0 : s3.data.regs.X0.toBitVec = foldAddr m0 := (hm3.regs .X0 _ rfl).trans (by
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    change off (rg d .X29) 8 = _
    rw [c2.ptrs.x29, off_off])
  have y1 : s3.data.regs.X1.toBitVec = laneAddr m0 := hm3.regs .X1 (.ptr 0 552) rfl
  have y2 : s3.data.regs.X2.toNat = lanes.size := (congrArg BitVec.toNat (hm3.regs .X2 (.reg .X0) rfl)).trans len
  have y3 : s3.data.regs.X3 = m0.regs.X4 := UInt64.toBitVec_inj.mp ((hm3.regs .X3 (.load 0 24 8) rfl).trans
    (slot_load (env := envAt m0 d) (r := 0) f2.frame (.tail _ (.head _))))
  have y4 : s3.data.regs.X4 = m0.regs.X5 := UInt64.toBitVec_inj.mp ((hm3.regs .X4 (.load 0 32 8) rfl).trans
    (slot_load (env := envAt m0 d) (r := 0) f2.frame (.tail _ (.tail _ (.head _)))))
  have hle : F + foldRowStack ≤ N := by native_decide
  have hpre3 : FoldRowPre s3.data := by
    change StackOk _ foldRowStack ∧ WhirIn _ s3.data.regs.X0.toBitVec 24 foldRowStack ∧
      WhirIn _ s3.data.regs.X1.toBitVec lanesBytes foldRowStack ∧ _
    rw [y0, y1, y2, y3, y4]
    refine ⟨f3.stackOk h.stk (by native_decide) hle, EachRow.localIn f3 h.stk (by native_decide) hle (by native_decide),
      EachRow.localIn f3 h.stk (by native_decide) hle (by native_decide), EachRow.argIn f3 h.stk h.alph hle, ?_, lanes_bound hlim _⟩
    exact NativeRustcVmArm.Transcript.Apart.symm' (apartFrameSub h.stk h.alph.2 (by decide : 552 + lanesBytes ≤ F))
  have hα : slice s3.data s3.data.regs.X3 s3.data.regs.X4 = alphasOf m0 := by
    rw [y3, y4]
    have hs : NativeRustcVm.Layout.Same m0.dmem s3.data.dmem m0.regs.X4.toBitVec (24 * m0.regs.X5.toNat) :=
      inputSame h f3 ⟨rg m0 .X4, 24 * m0.regs.X5.toNat⟩ (by simp [Inputs]) h.alph
    exact congrArg List.toArray (ewsOf_congr hs)
  have hvl : ewSlice s3.data s3.data.regs.X1.toBitVec s3.data.regs.X2.toNat = lanes := by
    rw [y1, y2]
    change (NativeRustcVm.ewsOf s3.data.dmem (laneAddr m0) lanes.size).toArray = lanes
    rw [mem3, ← Array.length_toList (xs := lanes), ewsOf_of_ewsAt vals, Array.toArray_toList]
  refine call_then pc3 hfold hpre3 fun ⟨d4, pc4⟩ hpc4 ⟨out, hc4, hsv4⟩ ↦ ?_
  simp only at hpc4
  subst pc4
  rw [y0, hα, hvl] at out
  rw [y0, y1] at hc4
  obtain ⟨f4, mem4⟩ := callTemps h.stk f3 hle (rs := [⟨foldAddr m0, 24⟩, ⟨laneAddr m0, lanesBytes⟩])
    (fun r hr p hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact tempAddr h.stk (o := 2096) (n := 24) (by native_decide) (by native_decide) hx
      · exact tempAddr h.stk (o := 552) (n := lanesBytes) (by native_decide) (by native_decide) hx) hc4 hsv4
  have c3 := c2.block hm2 hm3 (by native_decide)
  have a4 : Acc m0 d4 b w := (show Acc m0 s3.data b w from ⟨mem3 ▸ a2.batAt, mem3 ▸ a2.powAt⟩).keepStack h mem4
  change Eventually (step1 Host.exe) R ⟨d4, Host.addrOf (k + (b6Offset + b6.length))⟩
  rw [b6_next]
  exact next _ ⟨f4, c3.call hsv4, a4⟩ out

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
