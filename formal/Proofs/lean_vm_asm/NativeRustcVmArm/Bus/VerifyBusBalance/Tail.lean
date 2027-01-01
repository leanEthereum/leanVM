module

public import NativeRustcVmArm.Bus.VerifyBusBalance.Locs
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW63Extend.Names
public import NativeRustcVm.Tables.Same

/-! Publish the GKR point and the three cubic totals, then return the exact bus result. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

theorem FormsAt.of_same {d d' : Mem 64} {a : BitVec 64} {F : Array (Array FormW)}
    (h : FormsAt d a F) (hs : Same d d' a formsBytes) : FormsAt d' a F := by
  refine ⟨h.size, h.row_size, fun t ht s hs' ↦ ?_⟩
  have he : formsBytes = lit% busPointOff := busPointOff_eq
  have ht' : t < 6 := by rw [h.size, nTables, NativeVm.Math.Tables.tablesW_size] at ht; exact ht
  have hs'' := h.row_size t ht
  exact NativeRustcVm.Tables.FormBufAt.of_same (h.forms t ht s hs')
    (hs.sub (by rw [he, formBufBytes_eq]; omega))

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData} {k : Nat}

/-- The extension starts from an empty bus point buffer and copies the certified GKR point. -/
theorem tail_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L pub m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW63Extend.entryLabel) (BufEWExtendPre 63) (BufEWExtendPost 63))
    {d0 : Mem 64} {m : MachineData} (hf : Body m0 m) (T : SideTrack m0 d0 m.dmem)
    {res : BusResultW} {s : TState} (hr : (verifyBusBalance L pub).run s0 = some (res,s))
    (ts : TStateAt d0 m0.regs.X0.toBitVec a s) (cl : ClaimsWAt d0 m0.regs.X4.toBitVec res.claims)
    (hbp : NativeRustcVm.BufEWAt d0 (busPointBuf m0) 67 res.bytecodePoint.toList)
    (hbv : NativeRustcVm.EWAt d0 (busPointValue m0) res.bytecodeValue)
    (B : SideRegs m0 m res.point) (hn : res.point.size ≤ 63)
    (hpt : NativeRustcVm.EWsAt m.dmem (loc m0 3552) res.point.toList)
    (hforms : FormsAt m.dmem m0.regs.X3.toBitVec res.forms)
    {u v w : EW} (htot : res.totals = #[u,v,w])
    (hu : NativeRustcVm.EWAt m.dmem (loc m0 6816) u) (hv : NativeRustcVm.EWAt m.dmem (loc m0 6968) v)
    (hw : NativeRustcVm.EWAt m.dmem (loc m0 5072) w) :
    Eventually (step1 Host.exe) (Goal a s0 L pub m0) ⟨m, Host.addrOf (k+b62Offset)⟩ := by
  have hS := pre_stack h
  have hwf := side_wf h hf
  have hm : Match (sideEnv m0 m) sPoint m := match_side h hf
    ⟨(B.buf.trans (eval_ptr_off (by rfl) lit% busPointOff).symm), trivial⟩
  refine exec_then (b62_in_code.trans hp.1 (by simp [b62])) run_b62 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨sp, wr, miss, regs, ww, wz⟩ := cert62
  obtain ⟨hf', hs⟩ := side_block h hf hm hm' sp (by decide) wr
  have hn' : 3552 + 24 * res.point.size ≤ 7184 := by omega
  have T' := SideTrack.block h T hf hm' (by decide) hs (by decide)
  have kp := keepIv_block hm' hwf (sizes := [7184, lit% busBytes]) rfl (by decide) miss
  have hmpt : NativeRustcVm.EWsAt st.data.dmem (loc m0 3552) res.point.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hpt
      (kp.sameIn (lo := 3088) (hi := 5064) (n := 1512) (by decide) (by decide) (by decide))
      (by rw [Array.length_toList]; omega)
  have ukh : NativeRustcVm.EWAt st.data.dmem (loc m0 6816) u :=
    NativeRustcVm.Layout.EWAt.of_same hu
      (kp.sameIn (lo := 6816) (hi := 6840) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have vkh : NativeRustcVm.EWAt st.data.dmem (loc m0 6968) v :=
    NativeRustcVm.Layout.EWAt.of_same hv
      (kp.sameIn (lo := 6968) (hi := 6992) (n := 24) (by decide) (by decide) (by decide)) le_rfl
  have wkh := copy_ew hm' (r := 0) (dst := 6992) (src := 5072) rfl (by decide) ww hw
  have e0 : st.data.regs.X0.toBitVec = off m0.regs.X3.toBitVec lit% busPointOff := by
    change (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm'.regs .X0 (.ptr 1 lit% busPointOff) (regs.get (by simp)), eval_ptr_off (i := 1) (by rfl)]
    rfl
  have e1 : st.data.regs.X1.toBitVec = loc m0 3552 :=
    (hm'.regs .X1 (.reg .X23) (regs.get (by simp))).trans B.point
  have e2 : st.data.regs.X2.toNat = res.point.size :=
    congrArg UInt64.toNat (reg_of hm' (r := .X2) (r' := .X22) (regs.get (by simp))) |>.trans B.count
  have wz' : NativeRustcVm.WordAt st.data.dmem (off m0.regs.X3.toBitVec lit% busPointOff) 0 :=
    Transcript.wordAt_write hm' (r := 1) (o := lit% busPointOff) (v := .lit 0) rfl (by decide)
      (wz.get (by simp : (lit% busPointOff, Sym.lit 0) ∈ [(lit% busPointOff, .lit 0)]))
  have hz : NativeRustcVm.wordOf st.data.dmem st.data.regs.X0.toBitVec = 0 := by
    rw [e0]; exact NativeRustcVm.wordOf_of_wordAt wz'
  have hF' : FormsAt st.data.dmem m0.regs.X3.toBitVec res.forms := by
    apply FormsAt.of_same hforms
    have H := bus_window_keep h (o := 0) (n := formsBytes) (lo := lit% busPointOff) (hi := lit% (busPointOff + 8)) hs
      (by rw [busBytes_eq]; decide) (by simpa only [Nat.zero_add] using forms_le_bus)
      (by rw [busBytes_eq]; decide) (by rw [busBytes_eq]; decide) (.inl (by
        change 0 + busPointOff ≤ lit% busPointOff; rw [busPointOff_eq]))
    simpa only [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using H
  refine Fr.callLocal (o := 0) (n := 0) (X := BusWrite m0 lit% busPointOff 1520)
    hf' hS.2.1 le_ext keep_callee (slots_lo (by decide)) (by decide) (outs_not_frame h)
    (fun q hq ↦ .inl (.inr (.inl (bus_sub (pre_bus h).2.1 (by rw [busBytes_eq]; decide) hq))))
    hext hpc ?_ ?_ ?_
  · unfold BufEWExtendPre
    rw [hz, e0, e1, e2]
    exact ⟨by decide, (bus_local h hf' le_ext (by rw [busBytes_eq]; decide)).1,
      (loc_inOk h hf' le_ext hn').1,
      (apart_bus_slice h (bus_apart h le_rfl hn').symm
        (by rw [busBytes_eq]; decide) (by rw [busBytes_eq]; decide)).symm⟩
  · intro st' hq
    unfold BufEWExtendPost Changes at hq
    rw [e0] at hq
    exact ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq ↦ hq.elim .inr .inl, hq.2.2⟩
  · intro m2 hf2 hq sv hs2
    have hs2' : SameOutside st.data.dmem m2.dmem (fun q ↦ StackWrite m0 q ∨ BusWrite m0 lit% busPointOff 1520 q) :=
      NativeRustcVm.SameOutside.mono hs2 fun _ hq ↦ hq.elim (fun hq ↦ .inl (side_callee h hf' le_ext hq)) .inr
    have kf := keepIv_call hS hf'.sp le_ext hs2 (ivs := sharedIv ++ [(6816,6840),(6968,7016)])
      (by decide) (fun j hj hq ↦ outs_not_frame h _ (.inr (.inl (bus_sub (pre_bus h).2.1
        (by rw [busBytes_eq]; decide) hq))) (loc_in j (inIv_lt (by decide) hj)))
    have T2 := T'.step (kf.mono (ivSub (by decide))) hq.2.2.2.2 (block_side_write h
      (lo := lit% busPointOff) (hi := lit% busTotalsOff) hs2' (by decide))
    have hu2 := NativeRustcVm.Layout.EWAt.of_same ukh
      (kf.sameIn (lo := 6816) (hi := 6840) (n := 24) (by decide) (by decide) (by decide)) le_rfl
    have hv2 := NativeRustcVm.Layout.EWAt.of_same vkh
      (kf.sameIn (lo := 6968) (hi := 7016) (n := 24) (by decide) (by decide) (by decide)) le_rfl
    have hw2 := NativeRustcVm.Layout.EWAt.of_same wkh
      (kf.sameIn (lo := 6968) (hi := 7016) (n := 24) (by decide) (by decide) (by decide)) le_rfl
    have hF2 : FormsAt m2.dmem m0.regs.X3.toBitVec res.forms := by
      apply FormsAt.of_same hF'
      have H := bus_window_keep h (o := 0) (n := formsBytes) (hi := lit% busTotalsOff) hs2'
        (by rw [busBytes_eq]; decide) (by simpa only [Nat.zero_add] using forms_le_bus)
        (by rw [busBytes_eq]; decide) (by rw [busBytes_eq]; decide) (.inl (by
          change 0 + busPointOff ≤ lit% busPointOff; rw [busPointOff_eq]))
      simpa only [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using H
    have hslice : slice st.data st.data.regs.X1 st.data.regs.X2 = res.point := slice_of_ewsAt (e1 ▸ hmpt) e2
    have hbuf0 : NativeRustcVm.bufEWOf st.data.dmem st.data.regs.X0.toBitVec = [] := by
      unfold NativeRustcVm.bufEWOf
      rw [hz]
      rfl
    have hok : m2.regs.X0 = 1 ∧ NativeRustcVm.BufEWAt m2.dmem (off m0.regs.X3.toBitVec lit% busPointOff) 63
        res.point.toList := by
      have H := hq.1
      rw [hz, e2, hbuf0, hslice, e0] at H
      simpa only [UInt64.toNat_zero, Nat.zero_add, hn, ↓reduceIte, List.nil_append] using H
    have hnext : Host.addrOf (k + b62Offset + b62.length) = Host.addrOf (k+b63Offset) := by
      rw [Nat.add_assoc, b62_next]
    apply at_pc hnext
    refine Fr.runBlock hS N_ge rfl hf2 (b63_in_code.trans hp.1 (by simp [b63])) run_b63
      rfl rfl (by decide) (by decide) fun g hfg hdg hmg hpg ↦ ?_
    have test : (SBool.not (.bit .W32 (.reg .X0) 0)).eval
        (Env.ofMachine m2 [(base m0 7184, 7184)]) = false := by
      change (!(low .W32 m2.regs.X0.toBitVec).getLsbD 0) = false
      rw [hok.1]; rfl
    have e54 : g.pc = Host.addrOf (k+b64Offset) :=
      (pass_cond hpg test).trans (by rw [Nat.add_assoc, b63_next])
    have hb19 : (g.data.regs.getXReg .X19).toBitVec = m0.regs.X3.toBitVec := by
      rw [reg_of hmg (r' := .X19) (by decide), sv .X19 rfl]
      exact congrArg UInt64.toBitVec ((reg_of hm' (r := .X19) (r' := .X19) rfl).trans B.bus)
    have hg : Match (sideEnv m0 g.data) sTotals g.data := match_side h hfg
      ⟨hb19.trans (by
        show m0.regs.X3.toBitVec = (Sym.ptr 1 0).eval (Env.ofMachine g.data _)
        rw [eval_ptr_off (i := 1) (b := m0.regs.X3.toBitVec) (n := lit% busBytes) (by rfl)]; simp), trivial⟩
    refine exec_at (b64_in_code.trans hp.1 (by simp [b64])) run_b64 (side_wf h hfg) e54 hg
      fun last hl hpcl ↦ ?_
    obtain ⟨sp54, wr54, regs54, out54⟩ := cert64
    have wr' : FitsWrites a64 7088 lit% busBytecodePointOff lit% busTotalsOff = true := by decide +kernel
    obtain ⟨hfl, hsl⟩ := side_block h hfg hg hl sp54 (by decide) wr'
    have TF := SideTrack.block h (hdg ▸ T2) hfg hl (by decide) hsl (by decide)
    have huL := copy_ew hl (r := 1) (dst := lit% busTotalsOff) (src := 6816) rfl (by decide)
      (out54.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_left _ hp))) (by rw [hdg]; exact hu2)
    have hvL := copy_ew hl (r := 1) (dst := lit% (busTotalsOff + 24)) (src := 6968) rfl (by decide)
      (out54.sub (fun p hp ↦ List.mem_append_left _ (List.mem_append_right _ hp))) (by rw [hdg]; exact hv2)
    have hwL := copy_ew hl (r := 1) (dst := lit% (busTotalsOff + 48)) (src := 6992) rfl (by decide)
      (out54.sub (fun p hp ↦ List.mem_append_right _ hp)) (by rw [hdg]; exact hw2)
    have htotL : NativeRustcVm.EWsAt last.data.dmem (off m0.regs.X3.toBitVec busTotalsOff)
        res.totals.toList := by
      rw [htot, NativeRustcVm.ewsAt_iff, busTotalsOff_eq]
      intro i hi
      have hi' : i < 3 := hi
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · simpa only [off, NativeRustcVm.addr_add_add, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] using huL
      · simpa only [off, NativeRustcVm.addr_add_add, Nat.mul_one, Nat.reduceAdd, List.getElem_cons_succ, List.getElem_cons_zero] using hvL
      · simpa only [off, NativeRustcVm.addr_add_add, Nat.reduceMul, Nat.reduceAdd, List.getElem_cons_succ, List.getElem_cons_zero] using hwL
    have hpL : NativeRustcVm.BufEWAt last.data.dmem (off m0.regs.X3.toBitVec busPointOff) 63
        res.point.toList := by
      rw [busPointOff_eq]
      exact NativeRustcVm.Layout.BufEWAt.of_same (hdg ▸ hok.2)
        (bus_window_keep h (o := lit% busPointOff) (n := 1520) (lo := lit% busTotalsOff) (hi := lit% busBytecodePointOff) hsl
          (by rw [busBytes_eq]; decide) (by rw [busBytes_eq]; decide)
          (by rw [busBytes_eq]; decide) (by rw [busBytes_eq]; decide) (.inl (by decide))) le_rfl
    have hFL : FormsAt last.data.dmem m0.regs.X3.toBitVec res.forms := by
      apply FormsAt.of_same (hdg ▸ hF2)
      have H := bus_window_keep h (o := 0) (n := formsBytes) hsl (by rw [busBytes_eq]; decide)
        (by simpa only [Nat.zero_add] using forms_le_bus) (by rw [busBytes_eq]; decide)
        (by rw [busBytes_eq]; decide) (.inl (by change 0 + busPointOff ≤ lit% busTotalsOff; rw [busPointOff_eq]; decide))
      simpa only [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using H
    have bc := SideTrack.keepBytecode h TF
    have bc0 : Same d0 last.data.dmem (busPointBuf m0) 1616 := by
      simpa only [busPointBuf, off, NativeRustcVm.addr_add_add, Nat.add_zero] using
        bc.sub (o := 0) (k := 1616) (by decide)
    have bcp := NativeRustcVm.Layout.BufEWAt.of_same hbp bc0 (by decide)
    have bc1 : Same d0 last.data.dmem (busPointValue m0) 24 := by
      simpa only [busPointValue, off, NativeRustcVm.addr_add_add] using
        bc.sub (o := 1616) (k := 24) (by decide)
    have bcv := NativeRustcVm.Layout.EWAt.of_same hbv bc1 le_rfl
    have hbus : BusWAt last.data.dmem m0.regs.X3.toBitVec res :=
      BusWAt.of_formsAt hFL hpL (by rw [htot]; rfl) htotL
        (by simpa only [busBytecodePointOff_eq, busPointBuf, off, NativeRustcVm.addr_add_add,
          Nat.add_zero, bytecodePointCap, busPointCap] using bcp)
        (by simpa only [busBytecodeValueOff_eq, busPointValue, off, NativeRustcVm.addr_add_add] using bcv)
    have keepTC := TF.keepClaims h ts cl
    have returnPc : Labels.label label_28 = Host.addrOf (k+b66Offset) :=
      hp.label (label_of_infix b66_in_code rfl)
    simp only [PcOk] at hpcl
    refine at_pc (hpcl.trans returnPc) (exit_spec hp h hfl ?_ ?_)
    · rw [hr]
      apply UInt64.toBitVec_inj.mp
      change (last.data.regs.getXReg .X0).toBitVec = 1#64
      exact reg_lit hl (r := .X0) (n := 1) (regs54.get (by simp))
    · intro res' s' h'
      rw [hr] at h'
      cases h'
      exact ⟨keepTC.1, hbus, keepTC.2⟩

end

end NativeRustcVmArm.Bus.VerifyBusBalance
