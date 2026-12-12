module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.RowsSlots

/-! Opening blocks `b15`–`b19`: call `slot_weights` for both rows, then enter the word update. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVmArm.Sumcheck (load_word)
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (off weightsOff)
open LeanVM.Protocol.Verifier

private abbrev liveOffsets : List Nat := [32, 40, 104, 112, 128, 136, 144]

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

private structure RowRegs (m st : MachineData) : Prop where
  x19 : st.regs.X19 = m.regs.X2
  x20 : st.regs.X20.toBitVec = scA m
  x22 : st.regs.X22.toBitVec = oA m
  x24 : st.regs.X24.toBitVec = off (oA m) 8
  x28 : st.regs.X28.toBitVec = eqA m

private theorem RowRegs.keep {m x y : MachineData} (h : RowRegs m x)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X22, .X24, .X28], y.regs.getXReg r = x.regs.getXReg r) :
    RowRegs m y :=
  ⟨(hr .X19 (by simp)).trans h.x19, (congrArg UInt64.toBitVec (hr .X20 (by simp))).trans h.x20,
    (congrArg UInt64.toBitVec (hr .X22 (by simp))).trans h.x22,
    (congrArg UInt64.toBitVec (hr .X24 (by simp))).trans h.x24,
    (congrArg UInt64.toBitVec (hr .X28 (by simp))).trans h.x28⟩

private structure FirstRowAt (m base : MachineData) (n : Nat) (claim : KeccakClaimW) (p : Array EW)
    (st : MachineData) : Prop where
  body : Body m st
  kept : RowKeep m base st
  regs : RowRegs m st
  eq : EWsAt st.dmem (eqA m) (slotKernel n p).toList
  row : EWsAt st.dmem (inRowA m) (inputRow n claim p).toList
  w24 : WordAt st.dmem (loc m 24) (UInt64.ofBitVec (off m.regs.X4.toBitVec 288))
  x21 : st.regs.X21 = m.regs.X2 - 4
  x25 : st.regs.X25.toNat = 1
  x26 : st.regs.X26.toBitVec = off m.regs.X3.toBitVec 288

private structure BothRowsAt (m base : MachineData) (n : Nat) (first claim : KeccakClaimW)
    (p : Array EW) (st : MachineData) : Prop where
  body : Body m st
  kept : RowKeep m base st
  regs : RowRegs m st
  eq : EWsAt st.dmem (eqA m) (slotKernel n p).toList
  inputs : EWsAt st.dmem (inRowA m) (inputRow n claim p).toList
  committed : EWsAt st.dmem (comRowA m) (committedRow n first p).toList
  w24 : WordAt st.dmem (loc m 24) (UInt64.ofBitVec (off m.regs.X4.toBitVec 288))
  w96 : WordAt st.dmem (loc m 96) (UInt64.ofBitVec (comRowA m))

variable [Host] {k : Nat} {a : Region} {s t : TState} {inst iw p sl : Array EW}
  {first claim : KeccakClaimW} {m0 st st' : MachineData} {gamma value : EW}

private theorem keep_local (h : KeccakOpenPre a s inst first claim iw m0) {S : SState}
    (hm : Match (Env.ofMachine st [(fbA m0, 296)]) S st')
    (hwf : (Env.ofMachine st [(fbA m0, 296)]).WF)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow m0 keccakOpenStack) keccakOpenStack))
    (hw : ∀ o ∈ liveOffsets, ∀ w ∈ S.mem, w.r = 0 ∧ (w.off + w.n ≤ o ∨ o + 8 ≤ w.off)) :
    RowKeep m0 st st' :=
  ⟨hm.kept hwf, fun q hq ↦ hs q fun hp ↦ hq (Or.inl hp), fun o ho _ hp ↦
    row_word_keep hm hwf (frame_args h).2 hp (by simp [liveOffsets] at ho; omega) (hw o ho)⟩

omit [Host] in
private theorem row_footprint (b : Bool) {ss : MachineData}
    (h : Writes st st' slotWeightsStack [ewsRegion (rowDst b ss) 64]) :
    Changes st st' slotWeightsStack (rowDst b ss) 1024 := by
  intro q hq
  apply h q
  rintro ⟨r, hr, hp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hq (Or.inr hp)
  · exact hq (Or.inl hp)

private theorem keep_slot_call (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    (b : Bool) (hc : Changes st st' slotWeightsStack (rowDst b m0) 1024) (hsv : Saved st st') :
    Body m0 st' ∧ RowKeep m0 st st' := by
  obtain ⟨hb', hs⟩ := row_call_frame h hb (r := ewsRegion (rowDst b m0) 64) (by decide) hc hsv
    (fun _ hp ↦ Or.inr (row_dst_in b hp))
  exact ⟨hb', hsv.2.2, hs, fun o ho _ hp ↦ local_call_keep hb hp
    (by simp [liveOffsets] at ho; omega) (N := slotWeightsStack) (by decide) hc
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_rows, row_dst_in b hq⟩) Or.inl) h⟩

private theorem keep_eq_call (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    (b : Bool) {xs : Array EW} (hn : xs.size = 64) (hd : EWsAt st.dmem (eqA m0) xs.toList)
    (hc : Changes st st' slotWeightsStack (rowDst b m0) 1024) : EWsAt st'.dmem (eqA m0) xs.toList :=
  row_keep_64 h mem_eq (fun _ hq ↦ hq) hn hd hc fun q hq ↦
    hq.elim (fun hp ↦ Or.inr fun hq' ↦ NativeRustcVm.Apart.not_inRange (eq_rows_apart h)
      (Areas.ok (pre_areas h) (Or.inl mem_eq)).2 (Areas.ok (pre_areas h) (Or.inl mem_rows)).2
      hq' (row_dst_in b hp)) (fun hp ↦ Or.inl (hb.stack_in h.1 (by decide) hp))

private theorem keep_inputs_call (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {xs : Array EW} (hn : xs.size = 64) (hd : EWsAt st.dmem (inRowA m0) xs.toList)
    (hc : Changes st st' slotWeightsStack (comRowA m0) 1024) : EWsAt st'.dmem (inRowA m0) xs.toList := by
  have hnw : NoWrap (inRowA m0) 2048 := (Areas.ok (pre_areas h) (Or.inl mem_rows)).2
  have hn0 := NativeRustcVm.NoWrap.sub hnw (show 0 + 1024 ≤ 2048 by decide)
  have hn1 := NativeRustcVm.NoWrap.sub hnw (show 1024 + 1024 ≤ 2048 by decide)
  have hp := apart_in hnw (o := 0) (n := 1024) (o' := 1024) (n' := 1024) (by decide) (by decide)
  rw [NativeRustcVm.addr_add_zero] at hn0 hp
  have he : inRowA m0 + 1024#64 = comRowA m0 := NativeRustcVm.addr_add_add ..
  rw [he] at hn1 hp
  exact row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in false hq) hn hd hc fun _ hq ↦
    hq.elim (fun hh ↦ Or.inr fun hq' ↦ NativeRustcVm.Apart.not_inRange hp hn0 hn1 hq' hh)
      (fun hh ↦ Or.inl (hb.stack_in h.1 (by decide) hh))

private theorem input_call (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsw : ∀ g w sl, Spec (Labels.label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre g w sl) (SlotWeightsPost g w sl))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b15Offset))
    (hI : KernelAt a m0 t p sl gamma value inst.size u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b17Offset) ∧
      FirstRowAt m0 u.data inst.size claim p v.data) u := by
  have hn := (row_preFacts h).instSize
  have hs : (slotKernel inst.size p).size = 64 := slot_kernel_size (hn.symm ▸ hI.pointSize)
  obtain ⟨hwf, hm⟩ := match_body h hI.body
  have h40 : (Env.ofMachine u.data [(fbA m0, 296)]).load 0 40 8 = (m0.regs.X2 - 4).toBitVec :=
    load_word hI.w40
  refine exec_at (b15_in_code.trans hp.1 (by simp [b15])) e15 hwf hpc hm fun v hv pcv ↦ ?_
  obtain ⟨hbv, hstack⟩ := row_local h hI.body hv hwf (by decide) (by decide +kernel)
  have hkeepv := keep_local h hv hwf hstack (by decide +kernel)
  have hev := row_keep_64 h mem_eq (fun _ hq ↦ hq) hs hI.eq hstack (fun _ hq ↦ Or.inl hq)
  have h20 : (u.data.regs.getXReg .X20).toBitVec = scA m0 := hI.x20
  have h21 : (u.data.regs.getXReg .X21).toBitVec = off m0.regs.X4.toBitVec 288 := hI.x21
  have hargs : RowArgs false m0 v.data inst.size := by
    constructor
    · show (v.data.regs.getXReg .X0).toBitVec = _
      rw [hv.regs .X0 _ rfl]
      sym_simp
      simp only [Env.ofMachine_regs, h21, h40, pack_eq (row_preFacts h), shift_four, NativeRustcVm.addr_add_add]
      rfl
    · exact (congrArg UInt64.toNat (copyReg hv .X1 .X27 rfl)).trans hI.x27
    · show (v.data.regs.getXReg .X2).toBitVec = _
      rw [hv.regs .X2 _ rfl]; sym_simp; rw [Env.ofMachine_regs, h20]; rfl
    · change (v.data.regs.getXReg .X3).toBitVec = eqA m0 + 0#64
      rw [BitVec.add_zero]
      exact (hv.regs .X3 _ rfl).trans hI.x28
    · show (v.data.regs.getXReg .X4).toBitVec.toNat = _
      rw [hv.regs .X4 _ rfl]; rfl
    · show (v.data.regs.getXReg .X5).toBitVec = _
      rw [hv.regs .X5 _ rfl]; sym_simp; rw [Env.ofMachine_regs, h20]; rfl
  have hx21 := valueReg hv .X21 (v := m0.regs.X2 - 4) rfl h40
  have hw24 : WordAt v.data.dmem (loc m0 24) (UInt64.ofBitVec (off m0.regs.X4.toBitVec 288)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 24) (v := .reg .X21) rfl
      (by decide) (by decide +kernel)
    change WordAt v.data.dmem (loc m0 24) (UInt64.ofBitVec (u.data.regs.getXReg .X21).toBitVec) at hw
    rwa [h21] at hw
  refine call_then pcv (hsw _ _ _) (row_slot_pre h hbv false hargs hs hev) fun w pcw hpw ↦ ?_
  obtain ⟨hr, hrow, hch, hsv⟩ := hpw
  rw [hargs.dst, slot_row_model false hs] at hrow
  rw [hargs.dst] at hch
  have hc := row_footprint false hch
  obtain ⟨hbw, hkeepw⟩ := keep_slot_call h hbv false hc hsv
  have hew := keep_eq_call h hbv false hs hev hc
  have hw24' := local_call_keep hbv hw24 (by decide) (N := slotWeightsStack) (by decide) hc
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_rows, row_dst_in false hq⟩) Or.inl) h
  have hr' : (w.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr
  refine exec_at (b16_in_code.trans hp.1 (by simp [b16])) e16 (Env.wf_nil _) pcw (match_nil _)
    fun z hz pcz ↦ ?_
  simp only [PcOk, b16_length, b16Length] at pcz
  sym_simp at pcz
  simp only [Env.ofMachine_regs, hr'] at pcz
  rw [ite_eq_right (by decide)] at pcz
  have hbz := hbw.of_block (match_nil _) hz (Env.wf_nil _) rfl all_slots (by decide)
  have hd : z.data.dmem = w.data.dmem := hz.dmem_eq (Env.wf_nil _) rfl
  have hkv := KeccakGkr.Match.regs_keep hm hv [.X19, .X20, .X22, .X24, .X25, .X26, .X28] (by decide)
  have hkz := KeccakGkr.Match.regs_keep (match_nil _) hz [.X19, .X20, .X21, .X22, .X24, .X25, .X26, .X28]
    (by decide)
  have hregs : RowRegs m0 u.data := ⟨hI.x19, hI.x20, hI.x22, hI.x24, hI.x28⟩
  have hregsz := hregs.keep (y := z.data) fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (hkz _ (by simp)).trans ((hsv.1 _ rfl).trans (hkv _ (by simp)))
  refine .done _ ⟨pcz, hbz, hkeepv.trans (hkeepw.trans (RowKeep.of_dmem hd)), hregsz,
    hd ▸ hew, hd ▸ hrow, hd ▸ hw24', ?_, ?_, ?_⟩
  · exact (hkz .X21 (by simp)).trans ((hsv.1 .X21 rfl).trans hx21)
  · exact (congrArg UInt64.toNat ((hkz .X25 (by simp)).trans ((hsv.1 .X25 rfl).trans
      (hkv .X25 (by simp))))).trans hI.x25
  · exact (congrArg UInt64.toBitVec ((hkz .X26 (by simp)).trans ((hsv.1 .X26 rfl).trans
      (hkv .X26 (by simp))))).trans hI.x26

private theorem committed_call (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (hsw : ∀ g w sl, Spec (Labels.label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre g w sl) (SlotWeightsPost g w sl))
    {base : MachineData} {u : MachineState} (hpc : u.pc = Host.addrOf (k + b17Offset))
    (hs : (slotKernel inst.size p).size = 64) (hI : FirstRowAt m0 base inst.size claim p u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b19Offset) ∧
      BothRowsAt m0 base inst.size first claim p v.data) u := by
  obtain ⟨hwf, hm⟩ := match_body h hI.body
  refine exec_at (b17_in_code.trans hp.1 (by simp [b17])) e17 hwf hpc hm fun v hv pcv ↦ ?_
  obtain ⟨hbv, hstack⟩ := row_local h hI.body hv hwf (by decide) (by decide +kernel)
  have hkeepv := keep_local h hv hwf hstack (by decide +kernel)
  have hev := row_keep_64 h mem_eq (fun _ hq ↦ hq) hs hI.eq hstack (fun _ hq ↦ Or.inl hq)
  have hrSize : (inputRow inst.size claim p).size = 64 := NativeVm.Math.Keccak.slotRow_size ..
  have hiv := row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in false hq) hrSize hI.row hstack
    (fun _ hq ↦ Or.inl hq)
  have h20 : (u.data.regs.getXReg .X20).toBitVec = scA m0 := hI.regs.x20
  have h21 : (u.data.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 (inst.size - 4) :=
    (congrArg UInt64.toBitVec hI.x21).trans (pack_eq (row_preFacts h))
  have h26 : (u.data.regs.getXReg .X26).toBitVec = off m0.regs.X3.toBitVec 288 := hI.x26
  have hargs : RowArgs true m0 v.data inst.size := by
    constructor
    · show (v.data.regs.getXReg .X0).toBitVec = _
      rw [hv.regs .X0 _ rfl]
      sym_simp
      simp only [Env.ofMachine_regs, h26, h21, shift_four, NativeRustcVm.addr_add_add]
      rfl
    · exact (congrArg UInt64.toNat (copyReg hv .X1 .X25 rfl)).trans hI.x25
    · exact (hv.regs .X2 _ rfl).trans h20
    · show (v.data.regs.getXReg .X3).toBitVec = _
      rw [hv.regs .X3 _ rfl]; sym_simp
      rw [Env.ofMachine_regs, h20]
      change scA m0 + 107920#64 = scA m0 + 107520#64 + 400#64
      exact (NativeRustcVm.addr_add_add (scA m0) 107520 400).symm
    · show (v.data.regs.getXReg .X4).toBitVec.toNat = _
      rw [hv.regs .X4 _ rfl]; rfl
    · show (v.data.regs.getXReg .X5).toBitVec = _
      rw [hv.regs .X5 _ rfl]; sym_simp
      rw [Env.ofMachine_regs, h20]
      rfl
  have hw24 := row_word_keep hv hwf (frame_args h).2 hI.w24 (by decide) (by decide +kernel)
  have hw96 : WordAt v.data.dmem (loc m0 96) (UInt64.ofBitVec (comRowA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 96)
      (v := .bin .add .W64 (.reg .X20) (.lit 141312)) rfl (by decide) (by decide +kernel)
    have he : (Sym.bin .add .W64 (.reg .X20) (.lit 141312)).eval (Env.ofMachine u.data [(fbA m0, 296)]) =
        comRowA m0 := by
      sym_simp
      rw [Env.ofMachine_regs, h20]
      rfl
    rwa [he] at hw
  refine call_then pcv (hsw _ _ _) (row_slot_pre h hbv true hargs hs hev) fun w pcw hpw ↦ ?_
  obtain ⟨hr, hrow, hch, hsv⟩ := hpw
  rw [hargs.dst, slot_row_model true hs] at hrow
  rw [hargs.dst] at hch
  have hc := row_footprint true hch
  obtain ⟨hbw, hkeepw⟩ := keep_slot_call h hbv true hc hsv
  have hew := keep_eq_call h hbv true hs hev hc
  have hiw := keep_inputs_call h hbv hrSize hiv hc
  have keepW {o : Nat} {v' : UInt64} (ho : o + 8 ≤ 272) (hw : WordAt v.data.dmem (loc m0 o) v') :
      WordAt w.data.dmem (loc m0 o) v' := local_call_keep hbv hw ho (N := slotWeightsStack) (by decide) hc
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_rows, row_dst_in true hq⟩) Or.inl) h
  have hr' : (w.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr
  refine exec_at (b18_in_code.trans hp.1 (by simp [b18])) e18 (Env.wf_nil _) pcw (match_nil _)
    fun z hz pcz ↦ ?_
  simp only [PcOk, b18_length, b18Length] at pcz
  sym_simp at pcz
  simp only [Env.ofMachine_regs, hr'] at pcz
  rw [ite_eq_right (by decide)] at pcz
  have hbz := hbw.of_block (match_nil _) hz (Env.wf_nil _) rfl all_slots (by decide)
  have hd : z.data.dmem = w.data.dmem := hz.dmem_eq (Env.wf_nil _) rfl
  have hkv := KeccakGkr.Match.regs_keep hm hv [.X19, .X20, .X22, .X24, .X28] (by decide)
  have hkz := KeccakGkr.Match.regs_keep (match_nil _) hz [.X19, .X20, .X22, .X24, .X28] (by decide)
  have hregsz := hI.regs.keep (y := z.data) fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact (hkz _ (by simp)).trans ((hsv.1 _ rfl).trans (hkv _ (by simp)))
  exact .done _ ⟨pcz, hbz, hI.kept.trans (hkeepv.trans (hkeepw.trans (RowKeep.of_dmem hd))),
    hregsz, hd ▸ hew, hd ▸ hiw, hd ▸ hrow, hd ▸ keepW (by decide) hw24, hd ▸ keepW (by decide) hw96⟩

private theorem to_windows (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {base : MachineData} {u : MachineState} (hpc : u.pc = Host.addrOf (k + b19Offset))
    (hdata : KernelAt a m0 t p sl gamma value inst.size base)
    (hI : BothRowsAt m0 base inst.size first claim p u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b23Offset) ∧
      WinAt a m0 t p sl gamma value iw (slotKernel inst.size p) (inputRow inst.size claim p)
        (committedRow inst.size first p) v.data) u := by
  obtain ⟨hwf, hm⟩ := match_body h hI.body
  refine exec_at (b19_in_code.trans hp.1 (by simp [b19])) e19 hwf hpc hm fun v hv pcv ↦ ?_
  obtain ⟨hbv, hstack⟩ := row_local h hI.body hv hwf (by decide) (by decide +kernel)
  have hkeep := hI.kept.trans (keep_local h hv hwf hstack (by decide +kernel))
  obtain ⟨hts, hout⟩ := row_keep_live h hdata.ts hdata.out hkeep.kept hkeep.same
  have hn := (row_preFacts h).instSize
  have hs : (slotKernel inst.size p).size = 64 := slot_kernel_size (hn.symm ▸ hdata.pointSize)
  have hev := row_keep_64 h mem_eq (fun _ hq ↦ hq) hs hI.eq hstack (fun _ hq ↦ Or.inl hq)
  have hir := row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in false hq)
    (NativeVm.Math.Keccak.slotRow_size ..) hI.inputs hstack (fun _ hq ↦ Or.inl hq)
  have hcr := row_keep_64 h mem_rows (fun _ hq ↦ row_dst_in true hq)
    (NativeVm.Math.Keccak.slotRow_size ..) hI.committed hstack (fun _ hq ↦ Or.inl hq)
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
  have hno := (frame_args h).2
  have hw24 := row_word_keep hv hwf hno hI.w24 (by decide) (by decide +kernel)
  have hw96 := row_word_keep hv hwf hno hI.w96 (by decide) (by decide +kernel)
  have hw16 : WordAt v.data.dmem (loc m0 16) (UInt64.ofBitVec (scA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 16) (v := .reg .X20) rfl
      (by decide) (by decide +kernel)
    exact (show (u.data.regs.getXReg .X20).toBitVec = _ from hI.regs.x20) ▸ hw
  have hw48 : WordAt v.data.dmem (loc m0 48) (UInt64.ofBitVec (oA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 48) (v := .reg .X22) rfl
      (by decide) (by decide +kernel)
    exact (show (u.data.regs.getXReg .X22).toBitVec = _ from hI.regs.x22) ▸ hw
  have hw56 : WordAt v.data.dmem (loc m0 56) (UInt64.ofBitVec (iwA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 56)
      (v := .bin .add .W64 (.reg .X20) (.lit 143104)) rfl (by decide) (by decide +kernel)
    have he : (Sym.bin .add .W64 (.reg .X20) (.lit 143104)).eval (Env.ofMachine u.data [(fbA m0, 296)]) =
        iwA m0 := by
      sym_simp
      rw [Env.ofMachine_regs, show (u.data.regs.getXReg .X20).toBitVec = _ from hI.regs.x20]
      rfl
    rwa [he] at hw
  have hw88 : WordAt v.data.dmem (loc m0 88) (UInt64.ofBitVec (eqA m0)) := by
    have hw := Sumcheck.Match.wordAt_write hv (r := 0) (o := 88) (v := .reg .X28) rfl
      (by decide) (by decide +kernel)
    exact (show (u.data.regs.getXReg .X28).toBitVec = _ from hI.regs.x28) ▸ hw
  have hpc' : v.pc = Host.addrOf (k + b23Offset) := by
    simp only [PcOk] at pcv
    exact pcv.trans (hp.label (j := b23Offset) label_13_at)
  have hk := KeccakGkr.Match.regs_keep hm hv [.X19, .X20, .X22, .X24, .X28] (by decide)
  have hregs := hI.regs.keep hk
  refine .done _ ⟨hpc', hbv, ?_, valueReg hv .X9 rfl rfl, hregs.x19, hregs.x22, hregs.x24,
    valueReg hv .X26 rfl rfl, hregs.x28, hiw, hev, hir, hcr⟩
  exact ⟨hts, hout, hdata.pointSize, hw16, hw24, hkeep.word 32 (by decide) hdata.w32,
    hkeep.word 40 (by decide) hdata.w40, hw48, hw56, hw88, hw96,
    hkeep.word 104 (by decide) hdata.w104, hkeep.word 112 (by decide) hdata.words.w112,
    hkeep.word 128 (by decide) hdata.words.w128, hkeep.word 136 (by decide) hdata.words.w136,
    hkeep.word 144 (by decide) hdata.words.w144⟩

public section

/-- **`b10` to `b23`**: initialize the slot kernel and both rows before updating the committed row. -/
theorem rows_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsw : ∀ g w sl, Spec (Labels.label NativeRustcVmArm.Vm.SlotWeights.entryLabel)
      (SlotWeightsPre g w sl) (SlotWeightsPost g w sl))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b10Offset))
    (hI : ReadAt a m0 t p sl gamma value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b23Offset) ∧
      WinAt a m0 t p sl gamma value iw (slotKernel inst.size p) (inputRow inst.size claim p)
        (committedRow inst.size first p) v.data) u := by
  have hn := (row_preFacts h).instSize
  have hs : (slotKernel inst.size p).size = 64 := slot_kernel_size (hn.symm ▸ hI.pointSize)
  exact (rows_kernel hp h heq hpc hI).bind fun _ ⟨pc15, hkernel⟩ ↦
    (input_call hp h hsw pc15 hkernel).bind fun _ ⟨pc17, hi⟩ ↦
    (committed_call hp h hsw pc17 hs hi).bind fun _ ⟨pc19, hboth⟩ ↦
      to_windows hp h pc19 hkernel hboth

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
