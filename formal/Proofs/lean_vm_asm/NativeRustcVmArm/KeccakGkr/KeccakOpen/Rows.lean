module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.RowsSlots

/-! Initialize the input and committed rows, then hand off to the first window. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVmArm.Sumcheck (load_word)
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (off weightsOff)
open LeanVM.Protocol.Verifier

private abbrev liveOffsets : List Nat := [72, 120, 128, 136, 144, 328, 336, 344]

private structure RowKeep (m st st' : MachineData) : Prop where
  kept : Kept st.dmem st'.dmem
  same : SameOutside st.dmem st'.dmem (RowWrites m)
  word : ∀ o ∈ liveOffsets, ∀ {v : UInt64}, WordAt st.dmem (loc m o) v → WordAt st'.dmem (loc m o) v

private theorem RowKeep.trans {m x y z : MachineData} (h : RowKeep m x y) (h' : RowKeep m y z) :
    RowKeep m x z :=
  ⟨fun q hq ↦ h'.kept q (h.kept q hq), fun q hq ↦ (h'.same q hq).trans (h.same q hq),
    fun o ho _ hw ↦ h'.word o ho (h.word o ho hw)⟩

private theorem RowKeep.of_dmem {m x y : MachineData} (h : y.dmem = x.dmem) : RowKeep m x y := by
  constructor
  · rw [h]; exact fun _ hp ↦ hp
  · rw [h]; exact fun _ _ ↦ rfl
  · rw [h]; exact fun _ _ _ hp ↦ hp

private abbrev liveRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27]

private structure RowRegs (m : MachineData) (value : EW) (st : MachineData) : Prop where
  x19 : st.regs.X19.toBitVec = eqA m
  x20 : st.regs.X20.toBitVec = scA m
  x21 : st.regs.X21 = value.c1
  x22 : st.regs.X22.toBitVec = oA m
  x23 : st.regs.X23 = value.c2
  x24 : st.regs.X24 = m.regs.X2 - 4
  x25 : st.regs.X25 = value.c0
  x26 : st.regs.X26 = m.regs.X2
  x27 : st.regs.X27.toBitVec = off (oA m) 8

private theorem RowRegs.keep {m x y : MachineData} {value : EW} (h : RowRegs m value x)
    (hr : ∀ r ∈ liveRegs, y.regs.getXReg r = x.regs.getXReg r) : RowRegs m value y :=
  ⟨(congrArg UInt64.toBitVec (hr .X19 (by simp))).trans h.x19,
    (congrArg UInt64.toBitVec (hr .X20 (by simp))).trans h.x20,
    (hr .X21 (by simp)).trans h.x21,
    (congrArg UInt64.toBitVec (hr .X22 (by simp))).trans h.x22,
    (hr .X23 (by simp)).trans h.x23,
    (hr .X24 (by simp)).trans h.x24,
    (hr .X25 (by simp)).trans h.x25,
    (hr .X26 (by simp)).trans h.x26,
    (congrArg UInt64.toBitVec (hr .X27 (by simp))).trans h.x27⟩

private structure FirstRowAt (m base : MachineData) (n : Nat) (claim : KeccakClaimW) (p : Array EW)
    (value : EW) (st : MachineData) : Prop where
  body : Body m st
  kept : RowKeep m base st
  regs : RowRegs m value st
  eq : EWsAt st.dmem (eqA m) (slotKernel n p).toList
  row : EWsAt st.dmem (inRowA m) (inputRow n claim p).toList
  x28 : st.regs.X28.toNat = 1

private structure BothRowsAt (m base : MachineData) (n : Nat) (first claim : KeccakClaimW)
    (p : Array EW) (value : EW) (st : MachineData) : Prop where
  body : Body m st
  kept : RowKeep m base st
  regs : RowRegs m value st
  eq : EWsAt st.dmem (eqA m) (slotKernel n p).toList
  inputs : EWsAt st.dmem (inRowA m) (inputRow n claim p).toList
  committed : EWsAt st.dmem (comRowA m) (committedRow n first p).toList
  w96 : WordAt st.dmem (loc m 96) (UInt64.ofBitVec (comRowA m))

variable [Host] {k : Nat} {a : Region} {s t : TState} {inst iw p sl : Array EW}
  {first claim : KeccakClaimW} {m0 st st' : MachineData} {gamma value : EW}

private theorem keep_local (h : KeccakOpenPre a s inst first claim iw m0) {S : SState}
    (hm : Match (Env.ofMachine st [(fbA m0, 448)]) S st')
    (hwf : (Env.ofMachine st [(fbA m0, 448)]).WF)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow m0 keccakOpenStack) keccakOpenStack))
    (hw : ∀ o ∈ liveOffsets, ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + 8 ≤ w.off)) :
    RowKeep m0 st st' :=
  ⟨hm.kept hwf, fun q hq ↦ hs q fun hp ↦ hq (Or.inl hp), fun o ho _ hp ↦
    row_word_keep hm hwf (frame_ok h.1 frame_le).2.1 hp (by simp [liveOffsets] at ho; omega) (hw o ho)⟩

omit [Host] in
private theorem row_footprint (b : Bool) {ss : MachineData}
    (h : Writes st st' slotWeightsStack [ewsRegion (rowDst b ss) 64]) :
    Changes st st' slotWeightsStack (rowDst b ss) 1536 := by
  intro q hq
  apply h q
  rintro ⟨r, hr, hp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hq (Or.inr hp)
  · exact hq (Or.inl hp)

private theorem keep_slot_call (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    (b : Bool) (hc : Changes st st' slotWeightsStack (rowDst b m0) 1536) (hsv : Saved st st') :
    Body m0 st' ∧ RowKeep m0 st st' := by
  obtain ⟨hb', hs⟩ := row_call_frame h hb (r := ewsRegion (rowDst b m0) 64) (by decide) hc hsv
    (fun _ hp ↦ Or.inr (row_dst_in b hp))
  exact ⟨hb', hsv.2.2, hs, fun o ho _ hp ↦ local_call_keep hb hp
    (by simp [liveOffsets] at ho; omega) (N := slotWeightsStack) (by decide) hc
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_rows, row_dst_in b hq⟩) Or.inl) h⟩

private theorem keep_eq_call (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    (b : Bool) {xs : Array EW} (hn : xs.size = 64) (hd : EWsAt st.dmem (eqA m0) xs.toList)
    (hc : Changes st st' slotWeightsStack (rowDst b m0) 1536) : EWsAt st'.dmem (eqA m0) xs.toList :=
  row_keep_64 h mem_eq (fun _ hq ↦ hq) hn hd hc fun q hq ↦
    hq.elim (fun hp ↦ Or.inr fun hq' ↦ NativeRustcVm.Apart.not_inRange (eq_rows_apart h)
      (Areas.ok (pre_areas h) (Or.inl mem_eq)).2 (Areas.ok (pre_areas h) (Or.inl mem_rows)).2
      hq' (row_dst_in b hp)) (fun hp ↦ Or.inl (hb.stack_in h.1 (by decide) hp))

private theorem keep_inputs_call (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {xs : Array EW} (hn : xs.size = 64) (hd : EWsAt st.dmem (inRowA m0) xs.toList)
    (hc : Changes st st' slotWeightsStack (comRowA m0) 1536) : EWsAt st'.dmem (inRowA m0) xs.toList := by
  have hnw : NoWrap (inRowA m0) 3072 := (Areas.ok (pre_areas h) (Or.inl mem_rows)).2
  have hn0 := NativeRustcVm.NoWrap.sub hnw (show 0 + 1536 ≤ 3072 by decide)
  have hn1 := NativeRustcVm.NoWrap.sub hnw (show 1536 + 1536 ≤ 3072 by decide)
  have hp := apart_in hnw (o := 0) (n := 1536) (o' := 1536) (n' := 1536) (by decide) (by decide)
  rw [NativeRustcVm.addr_add_zero] at hn0 hp
  have he : inRowA m0 + 1536#64 = comRowA m0 := NativeRustcVm.addr_add_add ..
  rw [he] at hn1 hp
  exact row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in false hq) hn hd hc fun _ hq ↦
    hq.elim (fun hh ↦ Or.inr fun hq' ↦ NativeRustcVm.Apart.not_inRange hp hn0 hn1 hq' hh)
      (fun hh ↦ Or.inl (hb.stack_in h.1 (by decide) hh))

private theorem input_call (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsw : ∀ g w sl, Spec (Labels.label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre g w sl) (SlotWeightsPost g w sl))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b12Offset))
    (I : KernelAt a m0 t p sl gamma value inst.size u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b14Offset) ∧
      FirstRowAt m0 u.data inst.size claim p value v.data) u := by
  have hn := (row_preFacts h).instSize
  have hs : (slotKernel inst.size p).size = 64 := slot_kernel_size (hn.symm ▸ I.pointSize)
  obtain ⟨wf, hm⟩ := row_frame_match h.1 I.body
  have h24 : (u.data.regs.getXReg .X24).toBitVec = (m0.regs.X2 - 4).toBitVec := congrArg UInt64.toBitVec I.x24
  have h72 : (Env.ofMachine u.data [(fbA m0, 448)]).load 0 72 8 = off m0.regs.X4.toBitVec 424 :=
    (load_word (I.words (72, _) (by simp [rowKeepWords]))).trans (UInt64.toBitVec_ofBitVec _)
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) e12 wf hpc hm fun v hv pcv ↦ ?_
  obtain ⟨hbv, hstack⟩ := row_local h I.body hm hv wf (by decide) (by decide +kernel)
  have keepv := keep_local h hv wf hstack (by decide +kernel)
  have hev := row_keep_64 h mem_eq (fun _ hq ↦ hq) hs I.eq hstack (fun _ hq ↦ Or.inl hq)
  have hargs : RowArgs false m0 v.data inst.size := by
    constructor
    · show (v.data.regs.getXReg .X0).toBitVec = _
      rw [hv.regs .X0 _ rfl]
      sym_simp
      simp only [h72, Env.ofMachine_regs, h24, pack_eq (row_preFacts h), BitVec.mul_comm _ 24#64,
        ← BitVec.ofNat_mul]
      unfold off rowClaimA
      rw [BitVec.add_comm (BitVec.ofNat 64 (24 * (inst.size - 4))), NativeRustcVm.addr_add_add]
      rfl
    · exact (congrArg UInt64.toNat (copyReg hv .X1 .X29 rfl)).trans I.x29
    · show (v.data.regs.getXReg .X2).toBitVec = _
      rw [hv.regs .X2 _ rfl]; sym_simp
      rw [Env.ofMachine_regs, show (u.data.regs.getXReg .X20).toBitVec = _ from I.x20]; rfl
    · change (v.data.regs.getXReg .X3).toBitVec = eqA m0 + 0#64
      rw [BitVec.add_zero]
      exact (hv.regs .X3 _ rfl).trans I.x19
    · show (v.data.regs.getXReg .X4).toBitVec.toNat = _
      rw [hv.regs .X4 _ rfl]; rfl
    · show (v.data.regs.getXReg .X5).toBitVec = _
      rw [hv.regs .X5 _ rfl]; sym_simp
      rw [Env.ofMachine_regs, show (u.data.regs.getXReg .X20).toBitVec = _ from I.x20]; rfl
  refine call_then pcv (hsw _ _ _) (row_slot_pre h hbv false hargs hs hev) fun w pcw post ↦ ?_
  obtain ⟨hr, hrow, hch, hsv⟩ := post
  rw [hargs.dst, slot_row_model false hs] at hrow
  rw [hargs.dst] at hch
  have hc := row_footprint false hch
  obtain ⟨hbw, keepw⟩ := keep_slot_call h hbv false hc hsv
  have hew := keep_eq_call h hbv false hs hev hc
  have hr' : (w.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr
  refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) e13 (Env.wf_nil _) pcw (match_nil _)
    fun z hz pcz ↦ ?_
  simp only [PcOk, b13_length, b13Length] at pcz
  sym_simp at pcz
  simp only [Env.ofMachine_regs, hr'] at pcz
  rw [ite_eq_right (by decide)] at pcz
  have hbz := hbw.of_block (match_nil _) hz (Env.wf_nil _) rfl all_slots (by decide)
  have hd : z.data.dmem = w.data.dmem := hz.dmem_eq (Env.wf_nil _) rfl
  have kv := KeccakGkr.Match.regs_keep hm hv (.X28 :: liveRegs) (by decide)
  have kz := KeccakGkr.Match.regs_keep (match_nil _) hz (.X28 :: liveRegs) (by decide)
  have keep (r : XReg) (hr : r ∈ .X28 :: liveRegs) : z.data.regs.getXReg r = u.data.regs.getXReg r := by
    rw [kz r hr, hsv.1 r (by revert r hr; decide), kv r hr]
  have regs : RowRegs m0 value u.data := ⟨I.x19, I.x20, I.x21, I.x22, I.x23, I.x24, I.x25, I.x26, I.x27⟩
  refine .done _ ⟨pcz, hbz, keepv.trans (keepw.trans (RowKeep.of_dmem hd)),
    regs.keep (fun r hr ↦ keep r (by simp [hr])), hd ▸ hew, hd ▸ hrow,
    (congrArg UInt64.toNat (keep .X28 (by simp))).trans I.x28⟩

private theorem committed_call (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsw : ∀ g w sl, Spec (Labels.label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre g w sl) (SlotWeightsPost g w sl))
    {base : MachineData} {u : MachineState} (hpc : u.pc = Host.addrOf (k + b14Offset))
    (hs : (slotKernel inst.size p).size = 64)
    (I : FirstRowAt m0 base inst.size claim p value u.data)
    (w144 : WordAt u.data.dmem (loc m0 144) (UInt64.ofBitVec (off m0.regs.X3.toBitVec 424))) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b16Offset) ∧
      BothRowsAt m0 base inst.size first claim p value v.data) u := by
  obtain ⟨wf, hm⟩ := row_frame_match h.1 I.body
  refine exec_at (b14_in_code.trans hp.1 (by simp [b14])) e14 wf hpc hm fun v hv pcv ↦ ?_
  obtain ⟨hbv, hstack⟩ := row_local h I.body hm hv wf (by decide) (by decide +kernel)
  have keepv := keep_local h hv wf hstack (by decide +kernel)
  have hev := row_keep_64 h mem_eq (fun _ hq ↦ hq) hs I.eq hstack (fun _ hq ↦ Or.inl hq)
  have sz : (inputRow inst.size claim p).size = 64 := NativeVm.Math.Keccak.slotRow_size ..
  have hiv := row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in false hq) sz I.row hstack (fun _ hq ↦ Or.inl hq)
  have h20 : (u.data.regs.getXReg .X20).toBitVec = scA m0 := I.regs.x20
  have h24 : (u.data.regs.getXReg .X24).toBitVec = BitVec.ofNat 64 (inst.size - 4) :=
    (congrArg UInt64.toBitVec I.regs.x24).trans (pack_eq (row_preFacts h))
  have h144 : (Env.ofMachine u.data [(fbA m0, 448)]).load 0 144 8 = off m0.regs.X3.toBitVec 424 :=
    (load_word w144).trans (UInt64.toBitVec_ofBitVec _)
  have hargs : RowArgs true m0 v.data inst.size := by
    constructor
    · show (v.data.regs.getXReg .X0).toBitVec = _
      rw [hv.regs .X0 _ rfl]
      sym_simp
      simp only [h144, Env.ofMachine_regs, h24, BitVec.mul_comm _ 24#64, ← BitVec.ofNat_mul]
      unfold off rowClaimA
      rw [BitVec.add_comm (BitVec.ofNat 64 (24 * (inst.size - 4))), NativeRustcVm.addr_add_add]
      rfl
    · exact (congrArg UInt64.toNat (copyReg hv .X1 .X28 rfl)).trans I.x28
    · exact (hv.regs .X2 _ rfl).trans h20
    · show (v.data.regs.getXReg .X3).toBitVec = _
      rw [hv.regs .X3 _ rfl]; sym_simp; rw [Env.ofMachine_regs, h20]
      change scA m0 + 161880#64 = scA m0 + 161280#64 + 600#64
      exact (NativeRustcVm.addr_add_add (scA m0) 161280 600).symm
    · show (v.data.regs.getXReg .X4).toBitVec.toNat = _
      rw [hv.regs .X4 _ rfl]; rfl
    · show (v.data.regs.getXReg .X5).toBitVec = _
      rw [hv.regs .X5 _ rfl]; sym_simp; rw [Env.ofMachine_regs, h20]; rfl
  have w96 : WordAt v.data.dmem (loc m0 96) (UInt64.ofBitVec (comRowA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 96)
      (v := .bin .add .W64 (.reg .X20) (.lit 164352)) rfl (by decide) (by decide +kernel)
    have he : (Sym.bin .add .W64 (.reg .X20) (.lit 164352)).eval (Env.ofMachine u.data [(fbA m0, 448)]) =
        comRowA m0 := by
      sym_simp
      rw [Env.ofMachine_regs, h20]; rfl
    rwa [he] at hw
  refine call_then pcv (hsw _ _ _) (row_slot_pre h hbv true hargs hs hev) fun w pcw post ↦ ?_
  obtain ⟨hr, hrow, hch, hsv⟩ := post
  rw [hargs.dst, slot_row_model true hs] at hrow
  rw [hargs.dst] at hch
  have hc := row_footprint true hch
  obtain ⟨hbw, keepw⟩ := keep_slot_call h hbv true hc hsv
  have hew := keep_eq_call h hbv true hs hev hc
  have hiw := keep_inputs_call h hbv sz hiv hc
  have keepW {o : Nat} {x : UInt64} (ho : o + 8 ≤ 448) (hw : WordAt v.data.dmem (loc m0 o) x) :
      WordAt w.data.dmem (loc m0 o) x := local_call_keep hbv hw ho (N := slotWeightsStack) (by decide) hc
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_rows, row_dst_in true hq⟩) Or.inl) h
  have hr' : (w.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr
  refine exec_at (b15_in_code.trans hp.1 (by simp [b15])) e15 (Env.wf_nil _) pcw (match_nil _)
    fun z hz pcz ↦ ?_
  simp only [PcOk, b15_length, b15Length] at pcz
  sym_simp at pcz
  simp only [Env.ofMachine_regs, hr'] at pcz
  rw [ite_eq_right (by decide)] at pcz
  have hbz := hbw.of_block (match_nil _) hz (Env.wf_nil _) rfl all_slots (by decide)
  have hd : z.data.dmem = w.data.dmem := hz.dmem_eq (Env.wf_nil _) rfl
  have kv := KeccakGkr.Match.regs_keep hm hv liveRegs (by decide)
  have kz := KeccakGkr.Match.regs_keep (match_nil _) hz liveRegs (by decide)
  have regs := I.regs.keep (y := z.data) fun r hr ↦ by
    rw [kz r hr, hsv.1 r (by revert r hr; decide), kv r hr]
  exact .done _ ⟨pcz, hbz, I.kept.trans (keepv.trans (keepw.trans (RowKeep.of_dmem hd))),
    regs, hd ▸ hew, hd ▸ hiw, hd ▸ hrow, hd ▸ keepW (by decide) w96⟩

private theorem to_windows (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {base : MachineData} {u : MachineState} (hpc : u.pc = Host.addrOf (k + b16Offset))
    (K : KernelAt a m0 t p sl gamma value inst.size base)
    (I : BothRowsAt m0 base inst.size first claim p value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b18Offset) ∧
      WinAt a m0 t p sl gamma value iw (slotKernel inst.size p) (inputRow inst.size claim p)
        (committedRow inst.size first p) v.data) u := by
  obtain ⟨wf, hm⟩ := row_frame_match h.1 I.body
  refine exec_at (b16_in_code.trans hp.1 (by simp [b16])) e16 wf hpc hm fun v hv pcv ↦ ?_
  obtain ⟨hbv, hstack⟩ := row_local h I.body hm hv wf (by decide) (by decide +kernel)
  have keep := I.kept.trans (keep_local h hv wf hstack (by decide +kernel))
  obtain ⟨hts, hout⟩ := row_keep_live h K.ts K.out keep.kept keep.same
  have hn := (row_preFacts h).instSize
  have hs : (slotKernel inst.size p).size = 64 := slot_kernel_size (hn.symm ▸ K.pointSize)
  have hev := row_keep_64 h mem_eq (fun _ hq ↦ hq) hs I.eq hstack (fun _ hq ↦ Or.inl hq)
  have hir := row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in false hq)
    (NativeVm.Math.Keccak.slotRow_size ..) I.inputs hstack (fun _ hq ↦ Or.inl hq)
  have hcr := row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in true hq)
    (NativeVm.Math.Keccak.slotRow_size ..) I.committed hstack (fun _ hq ↦ Or.inl hq)
  have hIw : iw.size = keccakInputWords ∧ EWsAt m0.dmem (iwA m0) iw.toList := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsz, hat, _⟩ := h
    exact ⟨hsz, hat⟩
  have hiw : EWsAt v.data.dmem (iwA m0) iw.toList := by
    have hmem : ewsRegion (iwA m0) keccakInputWords ∈ rsOf a inst.size m0 := by simp
    have hw : EWsAt m0.dmem (off (iwA m0) 0) iw.toList := by
      simpa only [off, NativeRustcVm.addr_add_zero] using hIw.2
    have hw' := read_bytes h hbv hmem (o := 0) (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hIw.1]
      simp only [ewsRegion, Nat.zero_add, Nat.le_refl]) hw
    change EWsAt v.data.dmem (iwA m0 + BitVec.ofNat 64 0) iw.toList at hw'
    rwa [NativeRustcVm.addr_add_zero] at hw'
  have hno := (frame_ok h.1 frame_le).2.1
  have w96 := row_word_keep hv wf hno I.w96 (by decide) (by decide +kernel)
  have put {o : Nat} {r : XReg} {x : UInt64} (hx : u.data.regs.getXReg r = x)
      (hw : WordAt v.data.dmem (loc m0 o) (u.data.regs.getXReg r)) : WordAt v.data.dmem (loc m0 o) x := hx ▸ hw
  have w16 : WordAt v.data.dmem (loc m0 16) (m0.regs.X2 - 4) := put (r := .X24) I.regs.x24
    (Sumcheck.Match.wordAt_write hv (r := 0) (o := 16) (v := .reg .X24) rfl (by decide) (by decide +kernel))
  have w32 : WordAt v.data.dmem (loc m0 32) value.c0 := put (r := .X25) I.regs.x25
    (Sumcheck.Match.wordAt_write hv (r := 0) (o := 32) (v := .reg .X25) rfl (by decide) (by decide +kernel))
  have w40 : WordAt v.data.dmem (loc m0 40) value.c2 := put (r := .X23) I.regs.x23
    (Sumcheck.Match.wordAt_write hv (r := 0) (o := 40) (v := .reg .X23) rfl (by decide) (by decide +kernel))
  have w48 : WordAt v.data.dmem (loc m0 48) value.c1 := put (r := .X21) I.regs.x21
    (Sumcheck.Match.wordAt_write hv (r := 0) (o := 48) (v := .reg .X21) rfl (by decide) (by decide +kernel))
  have w56 : WordAt v.data.dmem (loc m0 56) m0.regs.X2 := put (r := .X26) I.regs.x26
    (Sumcheck.Match.wordAt_write hv (r := 0) (o := 56) (v := .reg .X26) rfl (by decide) (by decide +kernel))
  have w24 : WordAt v.data.dmem (loc m0 24) (UInt64.ofBitVec (off (oA m0) 8)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 24) (v := .reg .X27) rfl
      (by decide) (by decide +kernel)
    exact (show (u.data.regs.getXReg .X27).toBitVec = _ from I.regs.x27) ▸ hw
  have w64 : WordAt v.data.dmem (loc m0 64) (UInt64.ofBitVec (oA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 64) (v := .reg .X22) rfl
      (by decide) (by decide +kernel)
    exact (show (u.data.regs.getXReg .X22).toBitVec = _ from I.regs.x22) ▸ hw
  have w80 : WordAt v.data.dmem (loc m0 80) (UInt64.ofBitVec (iwA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 80)
      (v := .bin .add .W64 (.reg .X20) (.lit 166752)) rfl (by decide) (by decide +kernel)
    have he : (Sym.bin .add .W64 (.reg .X20) (.lit 166752)).eval (Env.ofMachine u.data [(fbA m0, 448)]) =
        iwA m0 := by
      sym_simp
      rw [Env.ofMachine_regs, show (u.data.regs.getXReg .X20).toBitVec = _ from I.regs.x20]
      rfl
    rwa [he] at hw
  have w88 : WordAt v.data.dmem (loc m0 88) (UInt64.ofBitVec (eqA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 88) (v := .reg .X19) rfl
      (by decide) (by decide +kernel)
    exact (show (u.data.regs.getXReg .X19).toBitVec = _ from I.regs.x19) ▸ hw
  have pc' : v.pc = Host.addrOf (k + b18Offset) := by
    simp only [PcOk] at pcv
    exact pcv.trans (hp.label (j := b18Offset) label_10_at)
  have x19 : v.data.regs.X19.toBitVec = eqA m0 :=
    (congrArg UInt64.toBitVec (KeccakGkr.Match.regs_keep hm hv [.X19] (by decide) .X19 (by simp))).trans I.regs.x19
  have mem {o : Nat} {x : UInt64} (ho : o ∈ liveOffsets) (hw : (o, x) ∈ rowKeepWords m0 gamma) :=
    keep.word o ho (K.words (o, x) hw)
  refine .done _ ⟨pc', hbv, ?_, valueReg hv .X22 rfl rfl, x19, w24, w64, w80, w88,
    mem (o := 120) (by decide) (by simp [rowKeepWords]),
    hiw, hev, hir, hcr⟩
  refine ⟨hts, hout, K.pointSize, w16, w32, w40, w48, w56,
    mem (o := 72) (by decide) (by simp [rowKeepWords]), w96,
    mem (o := 128) (by decide) (by simp [rowKeepWords]), mem (o := 136) (by decide) (by simp [rowKeepWords]), ?_⟩
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
  exact ⟨mem (o := 328) (by decide) (by simp [rowKeepWords]),
    mem (o := 336) (by decide) (by simp [rowKeepWords]), mem (o := 344) (by decide) (by simp [rowKeepWords])⟩

/-- Initialize the equality kernel and the two rows before updating the committed row. -/
public theorem rows_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsw : ∀ g w sl, Spec (Labels.label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre g w sl) (SlotWeightsPost g w sl))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b7Offset))
    (I : RowStart a m0 t p sl gamma value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b18Offset) ∧
      WinAt a m0 t p sl gamma value iw (slotKernel inst.size p) (inputRow inst.size claim p)
        (committedRow inst.size first p) v.data) u := by
  have hn := (row_preFacts h).instSize
  have hs : (slotKernel inst.size p).size = 64 := slot_kernel_size (hn.symm ▸ I.pointSize)
  exact (rows_kernel hp h heq hpc I).bind fun _ ⟨pc12, kernel⟩ ↦
    (input_call hp h hsw pc12 kernel).bind fun _ ⟨pc14, inputs⟩ ↦
    (committed_call hp h hsw pc14 hs inputs
      (inputs.kept.word 144 (by decide) (kernel.words (144, _) (by simp [rowKeepWords])))).bind fun _ ⟨pc16, both⟩ ↦
      to_windows hp h pc16 kernel both

end NativeRustcVmArm.KeccakGkr.KeccakOpen
