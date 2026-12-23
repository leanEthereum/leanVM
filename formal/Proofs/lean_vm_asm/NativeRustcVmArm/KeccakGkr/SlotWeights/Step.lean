module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.SegA

/-! Accumulate a lane across all 64 columns, with a cubic product per column. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVmArm.Bus.Gkr (at_pc)
open NativeRustcVm.Layout (Same)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment segments weights slots : Array EW}

private theorem column_match (h : Context m0 segment weights slots) {m : MachineData} (hb : Body m0 m)
    {a : BitVec 64} (hx : m.regs.X29.toBitVec = a + 16#64) :
    Match (Env.ofMachine m [(fb m0, 368), (a, 24)]) columnS m := by
  have hx' : (m.regs.getXReg .X29).toBitVec = a + 16#64 := hx
  exact match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned h.stack frame_le rfl, rfl, nofun, trivial⟩
    (by simpa [Sym.eval] using hb.sp)
    ⟨by simpa [Sym.eval] using hx', trivial⟩ trivial trivial trivial

omit [Host] in
private theorem column_wf (h : Context m0 segment weights slots) {m : MachineData} (hb : Body m0 m)
    {i : Nat} (hi : i < 64) : (Env.ofMachine m [(fb m0, 368), (cell (rowA m0) i, 24)]).WF := by
  have ho : 24 * i + 24 ≤ 1536 := by omega
  have hr := sub_ok (row_ok h) ho
  have ha := (Areas.apart_stack h.areas (w := ewsRegion (rowA m0) 64) List.mem_cons_self)
  have ap := Apart.sub (o' := 0) (n' := slotWeightsStack) ha (row_ok h).2
    (noWrap_stackBelow h.stack) ho (by simp) (by native_decide) (by native_decide)
  change Apart (cell (rowA m0) i) 24 _ _ at ap
  rw [NativeRustcVm.addr_add_zero] at ap
  exact Bus.wf_frame2 h.stack frame_le hb.kept hr ap

omit [Host] in
private theorem weights_cell (h : Context m0 segment weights slots) {m : MachineData} (hb : Body m0 m)
    {i : Nat} (hi : i < 1600) :
    NativeRustcVm.EWAt m.dmem (cell (wA m0) i) (weights.getD i 0) ∧
      Readable m (cell (wA m0) i) 24 ∧ OffStack m (cell (wA m0) i) 24 ewMulStack := by
  have ho : 24 * i + 24 ≤ 38400 := by omega
  have hr := sub_ok (weights_ok h) ho
  have ha := (Areas.stack_rs h.areas (r := ⟨wA m0, 38400⟩) (by simp [NativeRustcVm.KeccakGkr.weightsBytes])).symm
  have ap := Apart.sub (o' := 0) (n' := slotWeightsStack) ha (weights_ok h).2
    (noWrap_stackBelow h.stack) ho (by simp) (by native_decide) (by native_decide)
  exact ⟨ewsAt_getD (Body.weight_data h hb) (h.weightsSize ▸ hi),
    ⟨fun j hj ↦ hb.kept _ (hr.1 j hj), hr.2⟩,
    hb.apart h.stack.2.1 (by simpa only [NativeRustcVm.addr_add_zero] using ap) mul_le⟩

private theorem frame_writes {env : Env} {S : SState} {m : MachineData} (_ : Match env S m)
    (h : S.mem.all (fun w ↦ decide (w.r = 0 ∧ 128 ≤ w.off ∧ w.off + w.n ≤ 272)) = true) :
    ∀ w ∈ S.mem, w.r = 0 ∧ 128 ≤ w.off ∧ w.off + w.n ≤ 272 :=
  fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp h w hw)

private theorem column_step (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Mul) (hsz : segments.size = 2) {lane i : Nat} (hlane : lane < 25) (hi : i < 64)
    {m : MachineData} (hh : Inner m0 m segments weights slots lane i) (hf : Fixed m0 m segments slots)
    (hn : NativeRustcVm.WordAt m.dmem (localAddr m0 72) (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1))))) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + (if i + 1 = 64 then b12Offset else b10Offset)) ∧
      Inner m0 st.data segments weights slots lane (i + 1) ∧ Fixed m0 st.data segments slots ∧
      NativeRustcVm.WordAt st.data.dmem (localAddr m0 72) (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1)))))
      ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  let ra := cell (rowA m0) i
  let wa := cell (wA m0) (64 * lane + i)
  let env := Env.ofMachine m [(fb m0, 368), (ra, 24)]
  have fw : env.WF := column_wf h hh.frame hi
  have mm : Match env columnS m := column_match h hh.frame hh.rowPtr
  let v := partialRow segments weights slots lane i i
  have lv := load_ew (env := env) (r := 1) (o := 0) (x := v) (by
    change NativeRustcVm.EWAt m.dmem (ra + 0#64) v
    rw [BitVec.add_zero]; exact hh.row i hi)
  refine exec_then (b10_in_code.trans hp.1 (by simp [b10])) e10 fw mm fun st hm hpc ↦ ?_
  have hw := frame_writes hm (by native_decide)
  have hfr : Body m0 st.data := Fr.ofBlockW hh.frame mm hm fw rfl rfl (by simp) rfl frame_le h.stack.2.1
    savedSlots_le fun w hw' ↦ by
      obtain ⟨h0, _, he⟩ := hw w hw'
      exact Or.inl ⟨h0, by omega, fun q hq ↦ Or.inl (he.trans (by
        simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide))⟩
  have sameF : Same m.dmem st.data.dmem (localAddr m0 8) 120 := by
    apply Same.of_sameOutside (hm.sameOutside fw)
    intro j hj
    rw [NativeRustcVm.addr_add_add]
    exact Bus.Gkr.not_written fw (sizes := [368, 24]) rfl (r := 0) rfl (by omega)
      (fun w hmem ↦ by obtain ⟨e, he, _⟩ := hw w hmem; exact Or.inl ⟨e, Or.inr (by omega)⟩)
  have sameR : ElemsAt st.data.dmem (rowA m0) (partialRow segments weights slots lane i) 64 := by
    refine ElemsAt.keep hh.row (hm.sameOutside fw) ?_ (row_ok h).2
    intro a ha hw'
    exact row_avoids h ha (Bus.Written.inRange (r := 0) (sz := 368) rfl (frame_ok h hh.frame).2
      (fun w hw' ↦ by obtain ⟨e, _, he⟩ := hw w hw'; exact ⟨e, by omega⟩) hw')
  have hnext : retOf st.data = Host.addrOf (k + b11Offset) := by
    simpa only [PcOk, Nat.add_assoc, b10_next] using hpc.2
  have x0 : st.data.regs.X0.toBitVec = localAddr m0 248 := hm.regs .X0 _ rfl
  have x1 : st.data.regs.X1.toBitVec = localAddr m0 128 := hm.regs .X1 _ rfl
  have x2 : st.data.regs.X2.toBitVec = wa := by
    rw [show st.data.regs.X2 = st.data.regs.getXReg .X2 from rfl, hm.regs .X2 _ rfl]
    sym_simp
    rw [show env.regs .X20 = _ from hh.weightsPtr, show env.regs .X28 = _ from bits_of hh.offset]
    rw [BitVec.ofNat_add]
    have he : cell (wA m0) (64 * lane) + (BitVec.ofNat 64 (24 * i) + 16#64) - 16#64 =
        cell (wA m0) (64 * lane) + BitVec.ofNat 64 (24 * i) := by
      rw [← BitVec.add_assoc, BitVec.add_sub_cancel]
    rw [he, addr_cell]
  have prodIn : NativeRustcVm.EWAt st.data.dmem (localAddr m0 128)
      (NativeRustcVm.KeccakGkr.slotLaneFactor segments slots lane) := by
    have e := KeccakGkr.Match.ewAt_write3 hm (r := 0) (o := 128) (pre := []) (ws := [])
      (v0 := .reg .X25) (v1 := .reg .X27) (v2 := .reg .X19) rfl (by simp) rfl (by native_decide)
    exact hh.factor ▸ e
  obtain ⟨wAt, wOk, wOff⟩ := weights_cell h hfr (i := 64 * lane + i) (by omega)
  refine mul_call h hfr hmul ⟨hpc.1, hnext⟩ x0 (by rw [x1]; exact prodIn) (by rw [x2]; exact wAt)
    (by rw [x1]; exact local_ok h hfr (by native_decide)) (by rw [x2]; exact wOk)
    (by rw [x1]; exact local_offStack h hfr (by native_decide)) (by rw [x2]; exact wOff) fun t ht hpv sf sr hk ↦ ?_
  let env2 := Env.ofMachine t [(fb m0, 368), (ra, 24)]
  have sf := sf.sub (o := 0) (k := 120) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at sf
  have tx29 : t.regs.X29.toBitVec = ra + 16#64 := by
    rw [show t.regs.X29 = t.regs.getXReg .X29 from rfl, hk .X29 rfl, hm.regs .X29 _ rfl]
    rfl
  have tx28 : env2.regs .X28 = BitVec.ofNat 64 (24 * i + 16) := by
    change (t.regs.getXReg .X28).toBitVec = _
    rw [hk .X28 rfl, Bus.Gkr.reg_of hm (r' := .X28) rfl]
    exact bits_of hh.offset
  have t0 : env2.regs .X26 = v.c0.toBitVec := by
    change (t.regs.getXReg .X26).toBitVec = _
    rw [hk .X26 rfl, hm.regs .X26 _ rfl]; exact lv.1
  have t1 : env2.regs .X24 = v.c1.toBitVec := by
    change (t.regs.getXReg .X24).toBitVec = _
    rw [hk .X24 rfl, hm.regs .X24 _ rfl]; exact lv.2.1
  have t2 : env2.regs .X23 = v.c2.toBitVec := by
    change (t.regs.getXReg .X23).toBitVec = _
    rw [hk .X23 rfl, hm.regs .X23 _ rfl]; exact lv.2.2
  have fw2 : env2.WF := column_wf h ht hi
  have mm2 := column_match h ht tx29
  have lp := load_ew (env := env2) (r := 0) (o := 248) hpv
  refine exec_then (b11_in_code.trans hp.1 (by simp [b11])) e11 fw2 mm2 fun st2 hm2 pc ↦ ?_
  have ho : 24 * i + 24 ≤ 1536 := by omega
  have raOk := sub_ok (row_ok h) ho
  have hs : SameOutside t.dmem st2.data.dmem (InRange ra 24) :=
    NativeRustcVm.SameOutside.mono (hm2.sameOutside fw2) fun _ q ↦
      Bus.Written.inRange (r := 1) rfl raOk.2 (by native_decide) q
  have hin : ∀ q, InRange ra 24 q → InRange (rowA m0) 1536 q := fun _ hq ↦
    NativeRustcVm.InRange.of_sub hq (row_ok h).2 ho
  have ht2 : Body m0 st2.data := by
    refine ht.step (Match.sp_eq mm2 hm2 rfl) (by simp) (hm2.kept fw2) hs (fun q hq ↦ Or.inr (hin q hq)) ?_
    intro p hp j hj hq
    have hnw : NoWrap (fb m0) 368 := (frame_ok h ht).2
    rw [NativeRustcVm.addr_add_add] at hq
    exact row_avoids h (hin _ hq) (NativeRustcVm.inRange_add
      (by have := savedSlots_le p hp; omega) (by unfold NoWrap at hnw; have := savedSlots_le p hp; omega))
  have sv : NativeRustcVm.EWAt st2.data.dmem ra
      (v + NativeRustcVm.KeccakGkr.slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0) := by
    have q := KeccakGkr.Match.ewAt_write3 hm2 (pre := []) (ws := []) rfl (by simp) rfl (by native_decide)
    simp only [Sym.eval, t0, t1, t2, lp.1, lp.2.1, lp.2.2] at q
    sym_simp at q
    let b := NativeRustcVm.KeccakGkr.slotLaneFactor segments slots lane * weights.getD (64 * lane + i) 0
    change NativeRustcVm.EWAt st2.data.dmem (ra + 0#64)
      ⟨UInt64.ofBitVec (b.c0.toBitVec ^^^ v.c0.toBitVec),
        UInt64.ofBitVec (b.c1.toBitVec ^^^ v.c1.toBitVec),
        UInt64.ofBitVec (b.c2.toBitVec ^^^ v.c2.toBitVec)⟩ at q
    rw [BitVec.add_zero, BitVec.xor_comm b.c0.toBitVec, BitVec.xor_comm b.c1.toBitVec,
      BitVec.xor_comm b.c2.toBitVec] at q
    exact q
  have sameF2 : Same t.dmem st2.data.dmem (localAddr m0 8) 120 := by
    refine Same.of_sameOutside hs fun j hj hj' ↦ ?_
    have hf' : NoWrap (fb m0) 368 := (frame_ok h ht).2
    rw [NativeRustcVm.addr_add_add] at hj'
    exact row_avoids h (hin _ hj') (NativeRustcVm.inRange_add (by omega)
      (by unfold NoWrap at hf'; omega))
  have sf' := sameF.trans (sf.trans sameF2)
  have sn := sf'.sub (o := 64) (k := 8) (by native_decide)
  rw [NativeRustcVm.addr_add_add] at sn
  have hn' := NativeRustcVm.Layout.WordAt.of_same hn sn (by native_decide)
  have row := update_element (sr _ sameR) (row_ok h).2 hi hs sv
  rw [partialRow_next _ _ _ hi] at row
  have hinc : (BitVec.ofNat 64 (24 * i + 16) + 24#64) = BitVec.ofNat 64 (24 * (i + 1) + 16) := by
    rw [Nat.mul_add, Nat.mul_one, ← BitVec.ofNat_add]
  have hoff : st2.data.regs.X28.toNat = 24 * (i + 1) + 16 := by
    change (st2.data.regs.getXReg .X28).toBitVec.toNat = _
    rw [hm2.regs .X28 _ rfl]; sym_simp; rw [tx28, hinc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpc' : st2.pc = Host.addrOf (k + (if i + 1 = 64 then b12Offset else b10Offset)) := by
    change st2.pc = if SBool.eval env2
      (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X28) (.lit 24)) (.lit 1552))) = true then _ else _ at pc
    have hc : SBool.eval env2
        (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X28) (.lit 24)) (.lit 1552))) =
        decide (i + 1 ≠ 64) := by
      sym_simp
      rw [tx28, hinc]
      have hn : (BitVec.ofNat 64 (24 * (i + 1) + 16)).toNat = 24 * (i + 1) + 16 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases he : i + 1 = 64
      · rw [he]; rfl
      · have hb : (BitVec.ofNat 64 (24 * (i + 1) + 16)) ≠ 1552#64 := fun e ↦ by
          have h := congrArg BitVec.toNat e; rw [hn] at h; change _ = 1552 at h; omega
        simp [he, hb]
    rw [hc] at pc
    by_cases he : i + 1 = 64
    · simpa [he, Nat.add_assoc, b11_next] using pc
    · simpa [he, hp.label label_6_at, show label_6Offset = b10Offset by native_decide] using pc
  refine .done _ ⟨hpc', ⟨ht2, ?_, ?_, ?_, ?_, hoff, ?_, row⟩, hf.keep sf' hsz, hn'⟩
  · rw [show st2.data.regs.X22 = st2.data.regs.getXReg .X22 from rfl, Bus.Gkr.reg_of hm2 (r' := .X22) rfl,
      hk .X22 rfl, Bus.Gkr.reg_of hm (r' := .X22) rfl]
    exact hh.nextLane
  · rw [show st2.data.regs.X21 = st2.data.regs.getXReg .X21 from rfl, Bus.Gkr.reg_of hm2 (r' := .X21) rfl,
      hk .X21 rfl, Bus.Gkr.reg_of hm (r' := .X21) rfl]
    exact hh.remain
  · rw [show st2.data.regs.X20 = st2.data.regs.getXReg .X20 from rfl, Bus.Gkr.reg_of hm2 (r' := .X20) rfl,
      hk .X20 rfl, Bus.Gkr.reg_of hm (r' := .X20) rfl]
    exact hh.weightsPtr
  · rw [show st2.data.regs.X29 = st2.data.regs.getXReg .X29 from rfl, hm2.regs .X29 _ rfl]
    change ra + 40#64 = cell (rowA m0) (i + 1) + 16#64
    rw [show (40#64) = 24#64 + 16#64 from rfl, ← BitVec.add_assoc, show (24#64) = BitVec.ofNat 64 (24 * 1) from rfl,
      addr_cell]
  · rw [show st2.data.regs.X25 = st2.data.regs.getXReg .X25 from rfl, Bus.Gkr.reg_of hm2 (r' := .X25) rfl,
      hk .X25 rfl, Bus.Gkr.reg_of hm (r' := .X25) rfl,
      show st2.data.regs.X27 = st2.data.regs.getXReg .X27 from rfl, Bus.Gkr.reg_of hm2 (r' := .X27) rfl,
      hk .X27 rfl, Bus.Gkr.reg_of hm (r' := .X27) rfl,
      show st2.data.regs.X19 = st2.data.regs.getXReg .X19 from rfl, Bus.Gkr.reg_of hm2 (r' := .X19) rfl,
      hk .X19 rfl, Bus.Gkr.reg_of hm (r' := .X19) rfl]
    exact hh.factor

/-- The inner machine loop returns to the lane tail exactly after column 63. -/
theorem columns (hp : Placed code k) (h : Context m0 segment weights slots) (hmul : Mul)
    (hsz : segments.size = 2) {lane : Nat} (hlane : lane < 25) (fuel i : Nat) (he : i + fuel = 64)
    {m : MachineData} (hi : i < 64) (hh : Inner m0 m segments weights slots lane i)
    (hf : Fixed m0 m segments slots)
    (hn : NativeRustcVm.WordAt m.dmem (localAddr m0 72) (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1))))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b12Offset) ∧
      Inner m0 st.data segments weights slots lane 64 ∧ Fixed m0 st.data segments slots ∧
      NativeRustcVm.WordAt st.data.dmem (localAddr m0 72) (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1)))))
      ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  induction fuel generalizing i m with
  | zero => omega
  | succ fuel ih =>
    refine (column_step hp h hmul hsz hlane hi hh hf hn).bind fun st ⟨pc, hs, hf', hn'⟩ ↦ ?_
    by_cases e : i + 1 = 64
    · rw [ite_eq_left e] at pc
      exact .done _ ⟨pc, e ▸ hs, hf', hn'⟩
    · rw [ite_eq_right e] at pc
      exact at_pc pc (ih (i + 1) (by omega) (by omega) hs hf' hn')

end
end NativeRustcVmArm.KeccakGkr.SlotWeights
