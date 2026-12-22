module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Step

/-! Read the one or two active segment weights for each lane, then consume the lane. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.SlotWeights
open NativeRustcVmArm.Bus.Gkr (at_pc)
open NativeRustcVm.KeccakGkr (slotLaneFactor slotLaneFactor_one slotLaneFactor_two slotRowPrefix)
open NativeRustcVm.Layout (Same)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment segments weights slots : Array EW}

private abbrev regsKept := [XReg.X20, XReg.X22, XReg.X23, XReg.X24]

omit [Host] in
private theorem kept_callee (r : XReg) (hr : r ∈ regsKept) : calleeSaved r = true := by
  simp only [regsKept, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
private theorem Lane.keep {m t : MachineData} {lane : Nat} (p : Lane m0 m segments weights slots lane)
    (hb : Body m0 t) (hf : Same m.dmem t.dmem (localAddr m0 8) 120) (hsz : segments.size = 2)
    (hr : ElemsAt t.dmem (rowA m0) (fun i ↦ (slotRowPrefix segments weights slots lane).getD i 0) 64)
    (hk : ∀ r ∈ regsKept, t.regs.getXReg r = m.regs.getXReg r) :
    Lane m0 t segments weights slots lane :=
  ⟨hb, p.fixed.keep hf hsz,
    (congrArg UInt64.toNat (hk .X22 (by simp [regsKept]))).trans p.remaining,
    (congrArg UInt64.toNat (hk .X24 (by simp [regsKept]))).trans p.laneNum,
    (congrArg UInt64.toBitVec (hk .X20 (by simp [regsKept]))).trans p.weightsPtr,
    (congrArg UInt64.toBitVec (hk .X23 (by simp [regsKept]))).trans p.scratchPtr, hr⟩

private theorem local_writes {env : Env} {S : SState} {m : MachineData} (_ : Match env S m)
    {lo hi : Nat} (h : S.mem.all (fun w ↦ decide (w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi)) = true) :
    ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi :=
  fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp h w hw)

private theorem local_block (h : Context m0 segment weights slots) {m t : MachineData} (hb : Body m0 m)
    {S : SState} (hm : Match (Env.ofMachine m [(fb m0, 368)]) S t) (hsp : S.sp = .ptr 0 0)
    {lo : Nat} (hlo : 72 ≤ lo) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ 272) :
    Body m0 t ∧ Same m.dmem t.dmem (localAddr m0 8) 64 ∧
      (∀ f, ElemsAt m.dmem (rowA m0) f 64 → ElemsAt t.dmem (rowA m0) f 64) := by
  have fw := Bus.wf_frame h.stack frame_le hb.kept
  refine ⟨Bus.Fr.block hb h.stack.2.1 frame_le hm fw hsp ?_ (by simp) savedSlots_le, ?_, ?_⟩
  · intro w hx
    obtain ⟨h0, _, he⟩ := hw w hx
    exact ⟨h0, by omega, fun q hq ↦ Or.inl (he.trans (by
      simp only [savedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide))⟩
  · refine Same.of_sameOutside (hm.sameOutside fw) fun i hi ↦ ?_
    rw [NativeRustcVm.addr_add_add]
    exact Bus.Gkr.not_written fw (sizes := [368]) rfl (r := 0) rfl (by omega)
      (fun w hh ↦ by obtain ⟨h0, h1, _⟩ := hw w hh; exact Or.inl ⟨h0, Or.inr (by omega)⟩)
  · intro f hr
    refine ElemsAt.keep hr (hm.sameOutside fw) ?_ (row_ok h).2
    intro a ha hh
    exact row_avoids h ha (Bus.Written.inRange (r := 0) (sz := 368) rfl (frame_ok h hb).2
      (fun w hh ↦ by obtain ⟨h0, _, he⟩ := hw w hh; exact ⟨h0, by omega⟩) hh)

private theorem locals_same (h : Context m0 segment weights slots) {m t : MachineData} (hb : Body m0 m)
    {S : SState} (hm : Match (Env.ofMachine m [(fb m0, 368)]) S t)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ 128 ≤ w.off) : Same m.dmem t.dmem (localAddr m0 8) 120 := by
  have fw := Bus.wf_frame h.stack frame_le hb.kept
  refine Same.of_sameOutside (hm.sameOutside fw) fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add_add]
  exact Bus.Gkr.not_written fw (sizes := [368]) rfl (r := 0) rfl (by omega)
    (fun w hh ↦ by obtain ⟨h0, h1⟩ := hw w hh; exact Or.inl ⟨h0, Or.inr (by omega)⟩)

private theorem copy_kernel (hp : Placed code k) (h : Context m0 segment weights slots)
    (hcopy : Copy) (hsz : segments.size = 2) {m : MachineData} {lane : Nat}
    (p : Lane m0 m segments weights slots lane) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧
      Lane m0 st.data segments weights slots lane ∧
      NativeRustcVm.EWsAt st.data.dmem (localAddr m0 184) segments.toList)
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0, 368)]
  have fw : env.WF := Bus.wf_frame h.stack frame_le p.frame.kept
  have mm : Match env bodyS m := Bus.match_frame h.stack frame_le rfl p.frame.sp
  refine exec_then (b3_in_code.trans hp.1 (by simp [b3])) e3 fw mm fun st hm pc ↦ ?_
  have hm0 : st.data.dmem = m.dmem := hm.dmem_eq fw rfl
  have hb : Body m0 st.data := Fr.ofBlock p.frame mm hm fw rfl rfl rfl (by simp)
  have e0 : st.data.regs.X0.toBitVec = localAddr m0 184 := by
    rw [show st.data.regs.X0 = st.data.regs.getXReg .X0 from rfl, hm.regs .X0 _ rfl]
    sym_simp
    rw [show env.regs .X23 = _ from p.scratchPtr, NativeRustcVm.addr_add_add]
  have e1 : st.data.regs.X1.toBitVec = localAddr m0 80 := hm.regs .X1 _ rfl
  have e2 : st.data.regs.X2.toNat = 48 := congrArg BitVec.toNat (hm.regs .X2 _ rfl)
  have ok0 := local_ok h hb (o := 184) (n := 48) (by native_decide)
  have ok1 := local_ok h hb (o := 80) (n := 48) (by native_decide)
  have pre : MemcpyPre st.data := by
    unfold MemcpyPre
    rw [e0, e1, e2]
    exact ⟨ok0.1, ok1.1, ok0.2, ok1.2, (apart_in (frame_ok h hb).2
      (show 80 + 48 ≤ 184 by native_decide) (by decide : 184 + 48 ≤ 368)).symm⟩
  have pc' : st.pc = Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel ∧
      retOf st.data = Host.addrOf (k + b4Offset) := by
    simpa only [PcOk, Nat.add_assoc, b3_next] using pc
  refine Fr.leafIn hb h.stack.2.1 (N' := 0) (lo := 184) (n := 48) (by simpa using frame_le)
    (by native_decide) (by simp) (by native_decide) (fun _ ↦ row_avoids h) hcopy pc' pre ?_ fun t ht hc hk ↦ ?_
  · intro t hc
    refine ⟨NativeRustcVm.SameOutside.mono hc.2.2.1 (fun q hq ↦ Or.inr (Or.inl ?_)), hc.2.2.2⟩
    rw [e0, e2] at hq; exact hq
  · have hs := hc.2.2.1
    change SameOutside _ _ (InRange st.data.regs.X0.toBitVec st.data.regs.X2.toNat) at hs
    rw [e0, e2] at hs
    have hs' := NativeRustcVm.SameOutside.mono hs (fun q hq ↦ (Or.inl hq :
      InRange (localAddr m0 184) 48 q ∨ InRange (stackBelow st.data 0) 0 q))
    have sm := frame_same_call h hb (n := 0) (len := 120) (by simpa using frame_le) (by native_decide) (by native_decide) hs'
    have sr := row_same_call h hb (n := 0) (by simpa using frame_le) (by native_decide) hs' (hm0.symm ▸ p.row)
    have kp := Bus.KeepRegs.of_block (L := regsKept) hm (by native_decide)
    have rl := p.keep ht (hm0 ▸ sm) hsz sr (fun r hr ↦ (hk r (kept_callee r hr)).trans (kp r hr))
    have hb' := hc.2.1
    change BytesAt _ st.data.regs.X0.toBitVec (bytesOf st.data.dmem st.data.regs.X1.toBitVec st.data.regs.X2.toNat) at hb'
    rw [e0, e1, e2, hm0] at hb'
    have hb'' := bytes_copy (o := 0) (bs := segments.toList.flatMap NativeRustcVm.ewBytes)
      (by rw [NativeRustcVm.addr_add_zero]; exact p.fixed.kernel) hb'
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz])
    rw [NativeRustcVm.addr_add_zero] at hb''
    exact .done _ ⟨rfl, rl, hb''⟩

omit [Host] in
private theorem slot_input (h : Context m0 segment weights slots) {m : MachineData} (hb : Body m0 m)
    {j : Nat} (hj : j < slots.size) :
    NativeRustcVm.EWAt m.dmem (cell (slotsA m0) j) (slots.getD j 0) ∧
      Readable m (cell (slotsA m0) j) 24 ∧ OffStack m (cell (slotsA m0) j) 24 ewMulStack := by
  have h0 := Areas.ok h.areas (r := ewsRegion (slotsA m0) slots.size) (Or.inr (by simp))
  have ho : 24 * j + 24 ≤ 24 * slots.size := by omega
  have hr := sub_ok h0 ho
  have ha := (Areas.stack_rs h.areas (r := ewsRegion (slotsA m0) slots.size) (by simp)).symm
  have ap := Apart.sub (o' := 0) (n' := slotWeightsStack) ha h0.2 (noWrap_stackBelow h.stack)
    ho (by simp) (by native_decide) (by native_decide)
  change Apart (cell (slotsA m0) j) 24 _ _ at ap
  rw [NativeRustcVm.addr_add_zero] at ap
  exact ⟨ewsAt_getD (Body.slots_data h hb) hj,
    ⟨fun i hi ↦ hb.kept _ (hr.1 i hi), hr.2⟩, hb.apart h.stack.2.1 ap mul_le⟩

private abbrev factorRegs (m : MachineData) : EW := ⟨m.regs.X25, m.regs.X27, m.regs.X19⟩

omit [Host] in
private theorem ew_ext {a b : EW} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by
  cases a; cases b
  simp only [EW.mk.injEq]
  exact ⟨h0, h1, h2⟩

private theorem segment_muls (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Mul) (hsz : segments.size = 2) {m : MachineData} {lane : Nat} (hlane : lane < 25)
    (p : Lane m0 m segments weights slots lane)
    (q : NativeRustcVm.EWsAt m.dmem (localAddr m0 184) segments.toList) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b9Offset) ∧
      Lane m0 st.data segments weights slots lane ∧ factorRegs st.data = slotLaneFactor segments slots lane)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0, 368)]
  have fw : env.WF := Bus.wf_frame h.stack frame_le p.frame.kept
  have mm : Match env bodyS m := Bus.match_frame h.stack frame_le rfl p.frame.sp
  have szlt : 25 ≤ slots.size := by rcases h.slotSizes with e | e <;> omega
  have l48 : env.load 0 48 8 = slots.size.toUInt64.toBitVec :=
    load_word (p.fixed.words (48, slots.size.toUInt64) (by simp [locals]))
  refine exec_then (b4_in_code.trans hp.1 (by simp [b4])) e4 fw mm fun st hm pc ↦ ?_
  have ho := local_writes hm (lo := 128) (hi := 272) (by native_decide)
  obtain ⟨hb, _, hr⟩ := local_block h p.frame hm rfl (by native_decide) ho
  have sf := locals_same h p.frame hm fun w hh ↦ ⟨(ho w hh).1, (ho w hh).2.1⟩
  have p' := p.keep hb sf hsz (hr _ p.row) (Bus.KeepRegs.of_block hm (by native_decide))
  have sq : Same m.dmem st.data.dmem (localAddr m0 184) 48 := by
    refine Same.of_sameOutside (hm.sameOutside fw) fun i hi ↦ ?_
    rw [NativeRustcVm.addr_add_add]
    exact Bus.Gkr.not_written fw (sizes := [368]) rfl (r := 0) rfl (by omega)
      (fun w hw ↦ by
        have hh := of_decide_eq_true (List.all_eq_true.mp
          (show List.all _ (fun (v : Write) ↦ decide (v.off + v.n ≤ 184 ∨ 232 ≤ v.off)) = true from by native_decide)
          w hw)
        exact Or.inl ⟨(ho w hw).1, hh.imp (by omega) (by omega)⟩)
  have q' : NativeRustcVm.EWsAt st.data.dmem (localAddr m0 184) segments.toList :=
    NativeRustcVm.Layout.BytesAt.of_same q sq (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz])
  have pc' : st.pc = Host.addrOf (k + b5Offset) := by
    have he : SBool.eval env (.cmp .ult .W64 (.load 0 48 8) (.lit 25)) = false := by
      sym_simp
      rw [l48]
      rcases h.slotSizes with e | e <;> rw [e] <;> native_decide
    change st.pc = if SBool.eval env (.cmp .ult .W64 (.load 0 48 8) (.lit 25)) = true then _ else _ at pc
    rw [he] at pc
    simpa only [Bool.false_eq_true, ite_false, Nat.add_assoc, b4_next] using pc
  let env1 := Env.ofMachine st.data [(fb m0, 368)]
  have fw1 : env1.WF := Bus.wf_frame h.stack frame_le hb.kept
  have mm1 : Match env1 bodyS st.data := Bus.match_frame h.stack frame_le rfl hb.sp
  have ls : env1.load 0 64 8 = slotsA m0 := load_word (p'.fixed.words (64, m0.regs.X3) (by simp [locals]))
  refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5 fw1 pc' mm1 fun st1 hm1 pc1 ↦ ?_
  have hmem1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq fw1 rfl
  have hb1 : Body m0 st1.data := Fr.ofBlock hb mm1 hm1 fw1 rfl rfl rfl (by simp)
  have x0 : st1.data.regs.X0.toBitVec = localAddr m0 248 := hm1.regs .X0 _ rfl
  have x1 : st1.data.regs.X1.toBitVec = localAddr m0 184 := by
    rw [show st1.data.regs.X1 = st1.data.regs.getXReg .X1 from rfl, hm1.regs .X1 _ rfl]
    sym_simp; rw [show env1.regs .X23 = _ from p'.scratchPtr, NativeRustcVm.addr_add_add]
  have x2 : st1.data.regs.X2.toBitVec = cell (slotsA m0) lane := by
    rw [show st1.data.regs.X2 = st1.data.regs.getXReg .X2 from rfl, hm1.regs .X2 _ rfl]
    sym_simp; rw [ls, show env1.regs .X24 = _ from bits_of p'.laneNum, BitVec.add_comm, BitVec.mul_comm]
    rw [show (24#64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul]
  have x21 : st1.data.regs.X21.toBitVec = 24#64 := hm1.regs .X21 _ rfl
  have qa : NativeRustcVm.EWAt st1.data.dmem (localAddr m0 184) (segments.getD 0 0) := by
    rw [hmem1]
    simpa only [Nat.mul_zero, NativeRustcVm.addr_add_zero] using
      ewsAt_getD q' (i := 0) (by rw [hsz]; native_decide)
  obtain ⟨sa, so, ss⟩ := slot_input h hb1 (j := lane) (by omega)
  have next : st1.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧
      retOf st1.data = Host.addrOf (k + b6Offset) := by simpa only [PcOk, Nat.add_assoc, b5_next] using pc1
  refine mul_call h hb1 hmul next x0 (by rw [x1]; exact qa) (by rw [x2]; exact sa)
    (by rw [x1]; exact local_ok h hb1 (by native_decide)) (by rw [x2]; exact so)
    (by rw [x1]; exact local_offStack h hb1 (by native_decide)) (by rw [x2]; exact ss) fun t ht mul1 sm1 sr1 hk1 ↦ ?_
  have kr1 := Bus.KeepRegs.of_block (L := regsKept) hm1 (by native_decide)
  have sf1 := sm1.sub (o := 0) (k := 120) (by native_decide)
  rw [NativeRustcVm.addr_add_zero, hmem1] at sf1
  have pt := p'.keep ht sf1 hsz (sr1 _ (hmem1.symm ▸ p'.row))
    (fun r hr ↦ (hk1 r (kept_callee r hr)).trans (kr1 r hr))
  have k21 : t.regs.X21.toBitVec = 24#64 := (congrArg UInt64.toBitVec (hk1 .X21 rfl)).trans x21
  let env2 := Env.ofMachine t [(fb m0, 368)]
  have fw2 : env2.WF := Bus.wf_frame h.stack frame_le ht.kept
  have mm2 : Match env2 bodyS t := Bus.match_frame h.stack frame_le rfl ht.sp
  have l24 : env2.load 0 24 8 = (slots.size - 25).toUInt64.toBitVec :=
    load_word (pt.fixed.words (24, (slots.size - 25).toUInt64) (by simp [locals]))
  have prod := load_ew (env := env2) (r := 0) (o := 248) mul1
  refine exec_then (b6_in_code.trans hp.1 (by simp [b6])) e6 fw2 mm2 fun st2 hm2 pc2 ↦ ?_
  have hmem2 : st2.data.dmem = t.dmem := hm2.dmem_eq fw2 rfl
  have hb2 : Body m0 st2.data := Fr.ofBlock ht mm2 hm2 fw2 rfl rfl rfl (by simp)
  have p2 := pt.keep hb2 (fun _ _ ↦ by rw [hmem2]) hsz (hmem2.symm ▸ pt.row)
    (Bus.KeepRegs.of_block hm2 (by native_decide))
  have pp : factorRegs st2.data = segments.getD 0 0 * slots.getD lane 0 := by
    exact ew_ext (UInt64.toBitVec_inj.mp ((hm2.regs .X25 _ rfl).trans prod.1))
      (UInt64.toBitVec_inj.mp ((hm2.regs .X27 _ rfl).trans prod.2.1))
      (UInt64.toBitVec_inj.mp ((hm2.regs .X19 _ rfl).trans prod.2.2))
  have k21' : st2.data.regs.X21.toBitVec = 24#64 := (congrArg UInt64.toBitVec
    (Bus.Gkr.reg_of hm2 (r := .X21) (r' := .X21) rfl)).trans k21
  change st2.pc = if SBool.eval env2 (.cmp .ult .W64 (.load 0 24 8) (.lit 25)) = true then _ else _ at pc2
  rcases h.slotSizes with one | two
  · have he : SBool.eval env2 (.cmp .ult .W64 (.load 0 24 8) (.lit 25)) = true := by
      sym_simp; rw [l24, one]; native_decide
    rw [he] at pc2
    exact .done _ ⟨by simpa only [ite_true, hp.label label_5_at,
      show label_5Offset = b9Offset by native_decide] using pc2, p2,
      pp.trans (slotLaneFactor_one _ _ _ one).symm⟩
  · have he : SBool.eval env2 (.cmp .ult .W64 (.load 0 24 8) (.lit 25)) = false := by
      sym_simp; rw [l24, two]; native_decide
    rw [he] at pc2
    have pc2' : st2.pc = Host.addrOf (k + b7Offset) := by
      simpa only [Bool.false_eq_true, ite_false, Nat.add_assoc, b6_next] using pc2
    let env3 := Env.ofMachine st2.data [(fb m0, 368)]
    have fw3 : env3.WF := Bus.wf_frame h.stack frame_le hb2.kept
    have mm3 : Match env3 bodyS st2.data := Bus.match_frame h.stack frame_le rfl hb2.sp
    have l16 : env3.load 0 16 8 = cell (slotsA m0) 25 :=
      load_word (p2.fixed.words (16, UInt64.ofBitVec (cell (slotsA m0) 25)) (by simp [locals]))
    refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) e7 fw3 pc2' mm3 fun st3 hm3 pc3 ↦ ?_
    have hmem3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq fw3 rfl
    have hb3 : Body m0 st3.data := Fr.ofBlock hb2 mm3 hm3 fw3 rfl rfl rfl (by simp)
    have y0 : st3.data.regs.X0.toBitVec = localAddr m0 248 := hm3.regs .X0 _ rfl
    have y1 : st3.data.regs.X1.toBitVec = localAddr m0 208 := by
      rw [show st3.data.regs.X1 = st3.data.regs.getXReg .X1 from rfl, hm3.regs .X1 _ rfl]
      sym_simp; rw [show env3.regs .X23 = _ from p2.scratchPtr, NativeRustcVm.addr_add_add]
    have y2 : st3.data.regs.X2.toBitVec = cell (slotsA m0) (25 + lane) := by
      rw [show st3.data.regs.X2 = st3.data.regs.getXReg .X2 from rfl, hm3.regs .X2 _ rfl]
      sym_simp
      rw [l16, show env3.regs .X24 = _ from bits_of p2.laneNum, show env3.regs .X21 = _ from k21',
        BitVec.add_comm, BitVec.mul_comm, ← BitVec.ofNat_mul, addr_cell]
    have qpart : NativeRustcVm.EWAt st.data.dmem (localAddr m0 208) (segments.getD 1 0) := by
      have e := ewsAt_getD q' (i := 1) (by rw [hsz]; native_decide)
      rwa [NativeRustcVm.addr_add_add] at e
    have qb : NativeRustcVm.EWAt st3.data.dmem (localAddr m0 208) (segments.getD 1 0) := by
      rw [hmem3, hmem2]
      have e := sm1.sub (o := 200) (k := 24) (by native_decide)
      rw [NativeRustcVm.addr_add_add, hmem1] at e
      exact NativeRustcVm.Layout.BytesAt.of_same qpart e (by rw [NativeRustcVm.length_ewBytes])
    obtain ⟨sb, so', ss'⟩ := slot_input h hb3 (j := 25 + lane) (by omega)
    have next' : st3.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧
        retOf st3.data = Host.addrOf (k + b8Offset) := by simpa only [PcOk, Nat.add_assoc, b7_next] using pc3
    refine mul_call h hb3 hmul next' y0 (by rw [y1]; exact qb) (by rw [y2]; exact sb)
      (by rw [y1]; exact local_ok h hb3 (by native_decide)) (by rw [y2]; exact so')
      (by rw [y1]; exact local_offStack h hb3 (by native_decide)) (by rw [y2]; exact ss') fun u hu mul2 sm2 sr2 hk2 ↦ ?_
    have kr2 := Bus.KeepRegs.of_block (L := regsKept) hm3 (by native_decide)
    have sf2 := sm2.sub (o := 0) (k := 120) (by native_decide)
    rw [NativeRustcVm.addr_add_zero, hmem3] at sf2
    have pu := p2.keep hu sf2 hsz (sr2 _ (hmem3.symm ▸ p2.row))
      (fun r hr ↦ (hk2 r (kept_callee r hr)).trans (kr2 r hr))
    have old : factorRegs u = segments.getD 0 0 * slots.getD lane 0 := by
      have keep (r : XReg) (hc : calleeSaved r = true) (hr : r ∈ [.X25, .X27, .X19]) :=
        (hk2 r hc).trans (Bus.KeepRegs.of_block hm3 (by native_decide) r hr)
      change (⟨u.regs.getXReg .X25, u.regs.getXReg .X27, u.regs.getXReg .X19⟩ : EW) = _
      rw [keep .X25 rfl (by simp), keep .X27 rfl (by simp), keep .X19 rfl (by simp)]
      exact pp
    let env4 := Env.ofMachine u [(fb m0, 368)]
    have fw4 : env4.WF := Bus.wf_frame h.stack frame_le hu.kept
    have mm4 : Match env4 bodyS u := Bus.match_frame h.stack frame_le rfl hu.sp
    have prod' := load_ew (env := env4) (r := 0) (o := 248) mul2
    refine exec_then (b8_in_code.trans hp.1 (by simp [b8])) e8 fw4 mm4 fun st4 hm4 pc4 ↦ ?_
    have hd : st4.data.dmem = u.dmem := hm4.dmem_eq fw4 rfl
    have hb4 : Body m0 st4.data := Fr.ofBlock hu mm4 hm4 fw4 rfl rfl rfl (by simp)
    have p4 := pu.keep hb4 (fun _ _ ↦ by rw [hd]) hsz (hd.symm ▸ pu.row)
      (Bus.KeepRegs.of_block hm4 (by native_decide))
    refine .done _ ⟨by simpa only [PcOk, Nat.add_assoc, b8_next] using pc4, p4, ?_⟩
    rw [slotLaneFactor_two _ _ _ two, ← old]
    apply ew_ext
    · apply UInt64.toBitVec_inj.mp
      change (st4.data.regs.getXReg .X25).toBitVec = _
      rw [hm4.regs .X25 _ rfl]
      sym_simp; rw [prod'.1, BitVec.xor_comm]; rfl
    · apply UInt64.toBitVec_inj.mp
      change (st4.data.regs.getXReg .X27).toBitVec = _
      rw [hm4.regs .X27 _ rfl]
      sym_simp; rw [prod'.2.1, BitVec.xor_comm]; rfl
    · apply UInt64.toBitVec_inj.mp
      change (st4.data.regs.getXReg .X19).toBitVec = _
      rw [hm4.regs .X19 _ rfl]
      sym_simp; rw [prod'.2.2, BitVec.xor_comm]; rfl

private theorem lane_columns (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Mul) (hsz : segments.size = 2) {m : MachineData} {lane : Nat} (hlane : lane < 25)
    (p : Lane m0 m segments weights slots lane) (factor : factorRegs m = slotLaneFactor segments slots lane) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b12Offset) ∧
      Inner m0 st.data segments weights slots lane 64 ∧ Fixed m0 st.data segments slots ∧
      NativeRustcVm.WordAt st.data.dmem (localAddr m0 72) (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1)))))
      ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0, 368)]
  have fw : env.WF := Bus.wf_frame h.stack frame_le p.frame.kept
  have mm : Match env bodyS m := Bus.match_frame h.stack frame_le rfl p.frame.sp
  have l32 : env.load 0 32 8 = rowA m0 + 16#64 :=
    load_word (p.fixed.words (32, UInt64.ofBitVec (rowA m0 + 16#64)) (by simp [locals]))
  refine exec_then (b9_in_code.trans hp.1 (by simp [b9])) e9 fw mm fun st hm pc ↦ ?_
  have hw := local_writes hm (lo := 72) (hi := 80) (by native_decide)
  obtain ⟨hb, sm, sr⟩ := local_block h p.frame hm rfl (lo := 72) (by native_decide)
    (fun w hmem ↦ by obtain ⟨e, elo, ehi⟩ := hw w hmem; exact ⟨e, elo, by omega⟩)
  have sk : Same m.dmem st.data.dmem (localAddr m0 80) 48 := by
    refine Same.of_sameOutside (hm.sameOutside fw) fun i hi ↦ ?_
    rw [NativeRustcVm.addr_add_add]
    exact Bus.Gkr.not_written fw (sizes := [368]) rfl (r := 0) rfl (by omega)
      (fun w hh ↦ by obtain ⟨e, _, he⟩ := hw w hh; exact Or.inl ⟨e, Or.inl (by omega)⟩)
  have fx : Fixed m0 st.data segments slots := by
    constructor
    · intro q hq
      have hb : 8 ≤ q.1 ∧ q.1 + 8 ≤ 72 := by
        simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have e := sm.sub (o := q.1 - 8) (k := 8) (by omega)
      rw [NativeRustcVm.addr_add_add, show 8 + (q.1 - 8) = q.1 by omega] at e
      exact NativeRustcVm.Layout.WordAt.of_same (p.fixed.words q hq) e (by native_decide)
    · exact NativeRustcVm.Layout.BytesAt.of_same p.fixed.kernel sk
        (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsz])
  have wn := Bus.wordAt_write hm (r := 0) (o := 72)
    (v := .bin .add .W64 (.reg .X20) (.lit 1536)) rfl (by native_decide) (by native_decide)
  have wn' : NativeRustcVm.WordAt st.data.dmem (localAddr m0 72)
      (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1)))) := by
    have he : (.bin .add .W64 (.reg .X20) (.lit 1536) : Sym).eval env =
        cell (wA m0) (64 * (lane + 1)) := by
      sym_simp
      rw [show env.regs .X20 = _ from p.weightsPtr, Nat.mul_add, Nat.mul_one,
        show (1536#64) = BitVec.ofNat 64 (24 * 64) from rfl, addr_cell]
    rw [he] at wn
    exact wn
  have hinner : Inner m0 st.data segments weights slots lane 0 := by
    refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (st.data.regs.getXReg .X22).toBitVec.toNat = _
      rw [hm.regs .X22 _ rfl]; sym_simp
      rw [show env.regs .X24 = _ from bits_of p.laneNum, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · change (st.data.regs.getXReg .X21).toBitVec.toNat = _
      rw [hm.regs .X21 _ rfl]; sym_simp
      rw [show env.regs .X22 = _ from bits_of p.remaining]
      have hu : (64#64) ≤ BitVec.ofNat 64 (1600 - 64 * lane) := by
        change 64 ≤ (BitVec.ofNat 64 (1600 - 64 * lane)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [BitVec.toNat_sub_of_le hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change 1600 - 64 * lane - 64 = _
      omega
    · exact (congrArg UInt64.toBitVec (Bus.Gkr.reg_of hm (r := .X20) (r' := .X20) rfl)).trans p.weightsPtr
    · have he : st.data.regs.X29.toBitVec = rowA m0 + 16#64 := (hm.regs .X29 _ rfl).trans l32
      simpa only [cell, Nat.mul_zero, NativeRustcVm.addr_add_zero] using he
    · exact congrArg BitVec.toNat (hm.regs .X28 _ rfl)
    · change (⟨st.data.regs.getXReg .X25, st.data.regs.getXReg .X27, st.data.regs.getXReg .X19⟩ : EW) = _
      rw [Bus.Gkr.reg_of hm (r := .X25) (r' := .X25) rfl,
        Bus.Gkr.reg_of hm (r := .X27) (r' := .X27) rfl,
        Bus.Gkr.reg_of hm (r := .X19) (r' := .X19) rfl]
      exact factor
    · intro i hi
      change NativeRustcVm.EWAt st.data.dmem (cell (rowA m0) i) (partialRow segments weights slots lane 0 i)
      rw [partialRow, ite_eq_right (Nat.not_lt_zero _)]
      exact sr _ p.row i hi
  have pc' : st.pc = Host.addrOf (k + b10Offset) := by
    simpa only [PcOk, Nat.add_assoc, b9_next] using pc
  exact at_pc pc' (columns hp h hmul hsz hlane 64 0 rfl (by native_decide) hinner fx wn')

private theorem lane_tail (hp : Placed code k) (h : Context m0 segment weights slots)
    {lane : Nat} (hlane : lane < 25) {m : MachineData}
    (p : Inner m0 m segments weights slots lane 64) (hf : Fixed m0 m segments slots)
    (hn : NativeRustcVm.WordAt m.dmem (localAddr m0 72) (UInt64.ofBitVec (cell (wA m0) (64 * (lane + 1))))) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Host.addrOf (k + (if lane + 1 = 25 then b13Offset else b3Offset)) ∧
      Lane m0 st.data segments weights slots (lane + 1)) ⟨m, Host.addrOf (k + b12Offset)⟩ := by
  let env := Env.ofMachine m [(fb m0, 368)]
  have fw : env.WF := Bus.wf_frame h.stack frame_le p.frame.kept
  have mm : Match env bodyS m := Bus.match_frame h.stack frame_le rfl p.frame.sp
  have l72 : env.load 0 72 8 = cell (wA m0) (64 * (lane + 1)) := load_word hn
  refine exec_then (b12_in_code.trans hp.1 (by simp [b12])) e12 fw mm fun st hm pc ↦ ?_
  have hmem : st.data.dmem = m.dmem := hm.dmem_eq fw rfl
  have hb : Body m0 st.data := Fr.ofBlock p.frame mm hm fw rfl rfl rfl (by simp)
  have hf' : Fixed m0 st.data segments slots :=
    ⟨fun q hq ↦ by rw [hmem]; exact hf.words q hq, by rw [hmem]; exact hf.kernel⟩
  refine .done _ ⟨?_, ⟨hb, hf', ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hc : SBool.eval env (.not (.cmp .eq .W64 (.reg .X21) (.lit 0))) =
        decide (lane + 1 ≠ 25) := by
      sym_simp
      rw [show env.regs .X21 = _ from bits_of p.remain]
      by_cases he : lane + 1 = 25
      · rw [he]; rfl
      · have hb : BitVec.ofNat 64 (1600 - 64 * (lane + 1)) ≠ 0#64 := fun e ↦ by
          have hc := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
          change _ = 0 at hc
          omega
        simp [he, hb]
    change st.pc = if SBool.eval env (.not (.cmp .eq .W64 (.reg .X21) (.lit 0))) = true then _ else _ at pc
    rw [hc] at pc
    by_cases he : lane + 1 = 25
    · simpa [he, Nat.add_assoc, b12_next] using pc
    · simpa [he, hp.label label_2_at, show label_2Offset = b3Offset by native_decide] using pc
  · exact (congrArg UInt64.toNat (Bus.Gkr.reg_of hm (r := .X22) (r' := .X21) rfl)).trans p.remain
  · exact (congrArg UInt64.toNat (Bus.Gkr.reg_of hm (r := .X24) (r' := .X22) rfl)).trans p.nextLane
  · exact (hm.regs .X20 _ rfl).trans l72
  · exact hm.regs .X23 _ rfl
  · intro j hj
    rw [hmem]
    simpa only [partialRow, hj, ite_true] using p.row j hj

/-- Every active segment contributes once per lane; the outer loop visits 25 lanes. -/
theorem lanes (hp : Placed code k) (h : Context m0 segment weights slots)
    (hmul : Mul) (hcopy : Copy) (hsz : segments.size = 2) (fuel lane : Nat) (he : lane + fuel = 25)
    {m : MachineData} (hlt : lane < 25) (p : Lane m0 m segments weights slots lane) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b13Offset) ∧
      Lane m0 st.data segments weights slots 25) ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  induction fuel generalizing lane m with
  | zero => omega
  | succ fuel ih =>
    refine (copy_kernel hp h hcopy hsz p).bind fun s1 ⟨pc1, p1, q⟩ ↦ ?_
    refine at_pc pc1 ((segment_muls hp h hmul hsz hlt p1 q).bind fun s2 ⟨pc2, p2, f⟩ ↦ ?_)
    refine at_pc pc2 ((lane_columns hp h hmul hsz hlt p2 f).bind fun s3 ⟨pc3, p3, f3, n3⟩ ↦ ?_)
    refine at_pc pc3 ((lane_tail hp h hlt p3 f3 n3).bind fun s4 ⟨pc4, p4⟩ ↦ ?_)
    by_cases e : lane + 1 = 25
    · rw [ite_eq_left e] at pc4
      exact .done _ ⟨pc4, e ▸ p4⟩
    · rw [ite_eq_right e] at pc4
      exact at_pc pc4 (ih (lane + 1) (by omega) (by omega) p4)

end
end NativeRustcVmArm.KeccakGkr.SlotWeights
