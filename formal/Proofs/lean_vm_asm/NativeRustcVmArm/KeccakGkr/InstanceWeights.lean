module

public import Bridge.NativeRustcVmArm.Code.Vm.InstanceWeights.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Powers.Names
public import NativeRustcVmArm.KeccakGkr.InstanceWeights.Outer
public import NativeRustcVmArm.Spec.Arrays

/-! `instance_weights` builds the powers, fills a local buffer with the sixteen mask sums, and
copies its count and elements to the caller. -/

namespace NativeRustcVmArm.KeccakGkr.InstanceWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model
open NativeRustcVmArm.Vm.InstanceWeights NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)

public section

variable {H : Host} {k : Nat} {m0 : MachineData}

private theorem memset_local
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (h : InstanceWeightsPre m0) {s : MachineState} {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.Memset.entryLabel) next s)
    (hb : Body m0 s.data) {o n : Nat} (hon : o + n ≤ 976)
    (ha : s.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 o) (hn : s.data.regs.X2.toNat = n)
    {P : MachineState → Prop}
    (cont : ∀ s', s'.pc = next → Body m0 s'.data → Saved s.data s'.data →
      SameOutside s.data.dmem s'.data.dmem (InRange (fb m0 + BitVec.ofNat 64 o) n) →
      Eventually (step1 Host.exe) P s') : Eventually (step1 Host.exe) P s := by
  have hok := localOk h.1 hb (hon.trans (by native_decide))
  refine call_then hpc hmemset ⟨by rw [ha, hn]; exact hok.1, by rw [ha, hn]; exact hok.2⟩
    fun s' hc ⟨_, _, hs, hsv⟩ ↦ ?_
  rw [ha, hn] at hs
  have hb' := hb.call_local (n := 0) h.1 hFrame slots_le (by native_decide) (wsOff h) hs
    (fun p hp ↦ Or.inr (Or.inr (local_range h.1 hon hp))) hsv
  exact cont s' hc hb' hsv hs

private theorem power_off_stack (h : InstanceWeightsPre m0) {s : MachineData} (hb : Body m0 s) :
    OffStack s (fb m0 + BitVec.ofNat 64 powOff) 576 powersStack := by
  have hge : powersStack ≤ s.regs.SP.toBitVec.toNat := (hb.stackOk h.1 (by native_decide) (le_refl _)).2.1
  have hn : (fb m0).toNat + 1040 ≤ 2 ^ 64 := (frameOk h.1).2
  unfold OffStack Apart stackBelow
  right
  rw [NativeRustcVm.toNat_sub_ofNat hge, NativeRustcVm.toNat_add_ofNat (by change (fb m0).toNat + 8 < 2 ^ 64; omega)]
  have hsp : s.regs.SP.toBitVec = fb m0 := hb.sp
  have hle : powersStack ≤ (fb m0).toNat := by rwa [hsp] at hge
  rw [hsp]
  omega

private theorem powers_call (hp : Placed code k)
    (hpow : Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    (h : InstanceWeightsPre m0) {s : MachineState} (hc : s.pc = Host.addrOf (k + b1Offset))
    (hb : Body m0 s.data) (hx20 : s.data.regs.X20 = m0.regs.X1)
    {P : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (k + b2Offset) → Body m0 s'.data →
      NativeRustcVm.EWsAt s'.data.dmem (fb m0 + BitVec.ofNat 64 powOff) (powers (scalar m0) 24).toList →
      s'.data.regs.X19 = s.data.regs.X19 → s'.data.regs.X22 = s.data.regs.X22 →
      s'.data.regs.X21.toBitVec = 24#64 → Eventually (step1 Host.exe) P s') : Eventually (step1 Host.exe) P s := by
  have hs := h.1
  have hi := Areas.ok (areas h) (r := ewsRegion (input m0) 1) (Or.inr (by simp))
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) e1 (bodyWF hs hb) hc (bodyMatch hs hb) fun s1 hm1 hc1 ↦ ?_
  have hb1 : Body m0 s1.data := hb.write hs hFrame slots_le' (wsOff h)
    (bodyMatch hs hb) hm1 (bodyWF hs hb) rfl free_ok (by native_decide)
    (fun _ hw ↦ by obtain ⟨w, hw, _⟩ := hw; cases hw)
  have h0 : s1.data.regs.X0.toBitVec = input m0 :=
    (hm1.regs .X0 (.reg .X20) rfl).trans (congrArg UInt64.toBitVec hx20)
  have h1 : s1.data.regs.X1.toBitVec = fb m0 + BitVec.ofNat 64 powOff := hm1.regs .X1 (.ptr 0 powOff) rfl
  have h2 : s1.data.regs.X2.toNat = 24 :=
    (UInt64.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hm1.regs .X2 (.lit 24) rfl))
  have ia := Areas.stack_rs (areas h) (r := ewsRegion (input m0) 1) (by simp)
  have hap := (local_apart hs (o := powOff) (n := 576) (size := 24) (by native_decide) (by native_decide) (by native_decide) hi.2 ia).symm
  have hloc := localOk hs hb1 (o := powOff) (n := 576) (by native_decide)
  have hbase : NativeRustcVm.EWAt s1.data.dmem (input m0) (scalar m0) := by
    have he : NativeRustcVm.EWAt m0.dmem (input m0) (scalar m0) := NativeRustcVm.ewAt_of_mapped hi.1
    have he' := hb1.bytesAt (areas h) hs (r := ewsRegion (input m0) 1) (o := 0)
      (bs := NativeRustcVm.ewBytes (scalar m0)) (by simp)
      (by rw [NativeRustcVm.length_ewBytes]; exact Nat.le_refl 24)
      (by rw [NativeRustcVm.addr_add_zero]; exact he)
    rwa [NativeRustcVm.addr_add_zero] at he'
  have hscalar : NativeRustcVm.ewOf s1.data.dmem s1.data.regs.X0.toBitVec = scalar m0 := by
    rw [h0]; exact NativeRustcVm.ewOf_of_ewAt hbase
  refine call_then hc1 hpow ⟨hb1.stackOk hs (by native_decide) (le_refl _), ?_, ?_, ?_, ?_⟩
    fun s2 hc2 ⟨hpowers, hch, hsv⟩ ↦ ?_
  · unfold SliceOk
    rw [h1, h2]; exact ⟨hloc, power_off_stack h hb1⟩
  · rw [h0]; exact ⟨Mapped.kept' hi.1 hb1.kept, hi.2⟩
  · rw [h0]; exact hb1.apart_callee hs (le_refl _) ia.symm
  · rw [h0, h1, h2]; exact hap
  rw [h1, h2, hscalar] at hpowers
  rw [h1, h2] at hch
  have hb2 := hb1.call_local (n := powersStack) hs (le_refl _) slots_le (by native_decide) (wsOff h) hch
    (fun p hR ↦ hR.elim (fun hR ↦ Or.inr (Or.inr (local_range hs (o := powOff) (n := 576) (by native_decide) hR))) Or.inl) hsv
  refine cont s2 (by simpa [b1_length, b1Length, b1Offset, b2Offset] using hc2) hb2 hpowers
    ((hsv.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X19 (.reg .X19) rfl)))
    ((hsv.1 .X22 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X22 (.reg .X22) rfl))) ?_
  rw [show s2.data.regs.X21 = s1.data.regs.X21 from hsv.1 .X21 rfl]
  exact hm1.regs .X21 (.lit 24) rfl

private theorem prepare (hp : Placed code k)
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (h : InstanceWeightsPre m0) {s : MachineState} (hc : s.pc = Host.addrOf (k + b2Offset))
    (hb : Body m0 s.data)
    (hpow : NativeRustcVm.EWsAt s.data.dmem (fb m0 + BitVec.ofNat 64 powOff) (powers (scalar m0) 24).toList)
    (h19 : s.data.regs.X19 = m0.regs.X0) (h22 : s.data.regs.X22.toBitVec = fb m0 + BitVec.ofNat 64 powOff)
    (h21 : s.data.regs.X21.toBitVec = 24#64)
    {P : MachineState → Prop}
    (cont : ∀ s', s'.pc = Host.addrOf (k + b4Offset) → Inv m0 0 s'.data → Eventually (step1 Host.exe) P s') :
    Eventually (step1 Host.exe) P s := by
  have hs := h.1
  have hm : Match (Env.ofMachine s.data [(fb m0, frameBytes)]) bodyS s.data := bodyMatch hs hb
  have hwf := bodyWF hs hb
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf hc hm fun s1 hm1 hc1 ↦ ?_
  have hm1' : Match (Env.ofMachine s.data [(fb m0, frameBytes)]) (after b2 bodyS) s1.data := by
    rw [after_eq e2]; exact hm1
  have hn : (fb m0).toNat + frameBytes ≤ 2 ^ 64 := (frameOk hs).2
  have hl : ∀ w ∈ (after b2 bodyS).mem, w.r = 0 ∧ bufOff ≤ w.off ∧ w.off + w.n ≤ dataOff := by
    rw [after_eq e2]; native_decide
  have hwr p (hw : Written (Env.ofMachine s.data [(fb m0, frameBytes)]) (after b2 bodyS) p) :
      InRange (buf m0) 8 p := Written.inRange_sub (r := 0) rfl hn (by native_decide) hl hw
  have hb1 := hb.write_local (lo := 976) hs hFrame slots_le (by native_decide) (wsOff h) hm hm1' hwf rfl free_ok
    (by rw [after_eq e2]; native_decide) fun p hw ↦ Or.inr (local_range hs (o := bufOff) (by native_decide) (hwr p hw))
  have hcnt : NativeRustcVm.WordAt s1.data.dmem (buf m0) 16 := by
    exact Match.wordAt_write hm1 (r := 0) (sz := frameBytes) rfl (o := bufOff)
      (by native_decide) (v := .lit 16) (by native_decide)
  have hsame : SameOutside s.data.dmem s1.data.dmem (InRange (buf m0) 8) :=
    fun p hp' ↦ hm1'.get?_mem0 hwf fun hw ↦ hp' (hwr p hw)
  have hlen := powers_bytes_length (scalar m0)
  have hp1 := keep_local_bytes hsame hpow (by rw [hlen]; native_decide) (by native_decide) (.inl (by rw [hlen]))
  have ha : s1.data.regs.X0.toBitVec = dst m0 0 := hm1.regs .X0 (.ptr 0 dataOff) rfl
  have hn1 : s1.data.regs.X2.toNat = 384 :=
    (UInt64.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hm1.regs .X2 (.lit 384) rfl))
  refine memset_local hmemset h hc1 hb1 (o := dataOff) (n := 384) (by native_decide) ha hn1
    fun s2 hc2 hb2 hsv hsame2 ↦ ?_
  have hp2 := keep_local_bytes hsame2 hp1 (by rw [hlen]; native_decide) (by native_decide) (.inl (by rw [hlen]; native_decide))
  have hcnt2 := keep_local_bytes hsame2 hcnt (by native_decide) (by native_decide) (.inl (by native_decide))
  have r19 : s2.data.regs.X19 = m0.regs.X0 :=
    (hsv.1 .X19 rfl).trans ((UInt64.toBitVec_inj.mp (hm1.regs .X19 (.reg .X19) rfl)).trans h19)
  have r20 : s2.data.regs.X20.toBitVec = dst m0 0 :=
    (congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans (hm1.regs .X20 (.ptr 0 dataOff) rfl)
  have r21 : s2.data.regs.X21.toBitVec = 24#64 :=
    (congrArg UInt64.toBitVec (hsv.1 .X21 rfl)).trans ((hm1.regs .X21 (.reg .X21) rfl).trans h21)
  have r22 : s2.data.regs.X22.toBitVec = fb m0 + BitVec.ofNat 64 powOff :=
    (congrArg UInt64.toBitVec (hsv.1 .X22 rfl)).trans ((hm1.regs .X22 (.reg .X22) rfl).trans h22)
  let env := Env.ofMachine s2.data [(fb m0, frameBytes), (embedRegion.addr, 128)]
  have hfr := frameOk hs
  have hrd := embedOk h hb2
  have hap := local_apart_embed h (o := 0) (n := frameBytes) (by native_decide) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hap
  have wf : env.WF := Env.wf_of ⟨⟨Mapped.kept' hfr.1 hb2.kept, hfr.2⟩, hrd, trivial⟩
    (.cons (by simp only [List.mem_singleton, forall_eq]; exact hap) (List.pairwise_singleton _ _))
  have hm2 : Match env headS s2.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hFrame rfl, rfl, by simp, trivial⟩
      (by rw [hb2.sp]; exact (NativeRustcVm.addr_add_zero _).symm) ⟨r22, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3 wf
    (by simpa [b2_length, b2Length, b2Offset, b3Offset] using hc2) hm2 fun s3 hm3 hc3 ↦ ?_
  have hd := hm3.dmem_eq wf rfl
  have hb3 : Body m0 s3.data := hb2.write hs hFrame slots_le' (wsOff h) hm2 hm3 wf rfl free_ok (by native_decide)
    (fun _ hw ↦ by obtain ⟨w, hw, _⟩ := hw; cases hw)
  refine cont s3 (by simpa [PcOk, b3_length, b3Length, b3Offset, b4Offset] using hc3)
    ⟨hb3, ⟨hd ▸ hp2, hd ▸ hcnt2⟩, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hm3.regs .X8 (.label (itemLabel .rmfeEmbed)) rfl
  · exact hm3.regs .X9 (.ptr 0 32) rfl
  · exact hm3.regs .X10 (.lit 1) rfl
  · exact hm3.regs .X11 (.lit 0) rfl
  · exact hm3.regs .X12 (.lit 2) rfl
  · exact (UInt64.toBitVec_inj.mp (hm3.regs .X19 (.reg .X19) rfl)).trans r19
  · exact (hm3.regs .X20 (.reg .X20) rfl).trans r20
  · exact (hm3.regs .X21 (.reg .X21) rfl).trans r21

private theorem finish (hp : Placed code k)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (h : InstanceWeightsPre m0) {s : MachineState} (hc : s.pc = Host.addrOf (k + b7Offset)) (hi : Inv m0 16 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ InstanceWeightsPost m0 s'.data) s := by
  have hs := h.1
  have hA := areas h
  have hm : Match (Env.ofMachine s.data [(fb m0, frameBytes)]) bodyS s.data := bodyMatch hs hi.body
  have hwf := bodyWF hs hi.body
  have hook := Areas.ok hA (r := ⟨result m0, 392⟩) (Or.inl (by simp))
  refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) e7 hwf hc hm fun s1 hm1 hc1 ↦ ?_
  have hd := hm1.dmem_eq hwf rfl
  have hb1 := hi.body.write hs hFrame slots_le' (wsOff h) hm hm1 hwf rfl free_ok (by native_decide)
    (fun _ hw ↦ by obtain ⟨w, hw, _⟩ := hw; cases hw)
  have hbuf : NativeRustcVm.BufEWAt s1.data.dmem (buf m0) 16 (keccakInstanceWeights (scalar m0)).toList := by
    rw [hd]
    refine ⟨by rw [Array.length_toList, iw_size], ?_, ?_⟩
    · rw [Array.length_toList, iw_size]; exact hi.contents.count
    · rw [NativeRustcVm.ewsAt_iff]
      intro i hil
      have hil' : i < 16 := by rwa [Array.length_toList, iw_size] at hil
      have hw := hi.weights i hil'
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hil, Option.getD_some] at hw
      rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
      change NativeRustcVm.EWAt s.data.dmem (fb m0 + BitVec.ofNat 64 (584 + (8 + 24 * i))) _
      rw [← Nat.add_assoc]
      exact hw
  have h0 : s1.data.regs.X0.toBitVec = result m0 := (hm1.regs .X0 (.reg .X19) rfl).trans (congrArg UInt64.toBitVec hi.x19)
  have h1 : s1.data.regs.X1.toBitVec = buf m0 := hm1.regs .X1 (.ptr 0 bufOff) rfl
  have h2 : s1.data.regs.X2.toNat = 392 :=
    (UInt64.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hm1.regs .X2 (.lit 392) rfl))
  have hsrc := localOk hs hb1 (o := bufOff) (n := 392) (by native_decide)
  have ha := (local_apart hs (o := bufOff) (n := 392) (size := 392) (by native_decide) (by native_decide) (by native_decide) hook.2
    (Areas.apart_stack hA (w := ⟨result m0, 392⟩) (by simp)).symm).symm
  refine call_then hc1 hmemcpy ⟨?_, ?_, ?_, ?_, ?_⟩ fun s2 hc2 ⟨_, hcopy, hch, hsv⟩ ↦ ?_
  · rw [h0, h2]; exact Mapped.kept' hook.1 hb1.kept
  · rw [h1, h2]; exact hsrc.1
  · rw [h0, h2]; exact hook.2
  · rw [h1, h2]; exact hsrc.2
  · rw [h0, h1, h2]; exact ha
  rw [h0, h1, h2] at hcopy
  rw [h0, h2] at hch
  have hout := BufEWAt.copy hbuf hcopy
  have hb2 := hb1.call (n := 0) hs hFrame slots_le' (wsOff h) hch
    (fun p hp' ↦ Or.inr ⟨⟨result m0, 392⟩, List.mem_singleton.mpr rfl, hp'⟩) hsv
  refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) e8 (bodyWF hs hb2)
    (by simpa [b7_length, b7Length, b7Offset, b8Offset] using hc2) (bodyMatch hs hb2) fun s3 hm3 hc3 ↦ .done _ ?_
  obtain ⟨hsv', h30, hdm⟩ := hb2.saved hm3 (bodyWF hs hb2)
    (List.mem_map.mpr ⟨(992, .X30), by simp [slots], rfl⟩) (by native_decide) rfl
  refine ⟨?_, hdm ▸ hout, ?_, hsv'⟩
  · simp only [PcOk] at hc3
    rw [hc3]
    simp only [retOf, h30]
  · intro p hp'
    rw [hdm]
    exact hb2.same p hp'

/-- `instance_weights` returns all sixteen cubic RMFE weights and preserves the caller's frame. -/
theorem instanceWeights_spec (hp : Placed code k)
    (hpow : Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost) :
    Spec (Labels.label NativeRustcVmArm.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost := by
  intro m0 h
  have hs := h.1
  have hfr := frameOk hs
  rw [hp.label (j := entryOffset) entry_at]
  have hm : Match (Env.ofMachine m0 [(fb m0, frameBytes)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hFrame rfl, trivial⟩
      (by change _ = _ - BitVec.ofNat 64 frameBytes + BitVec.ofInt 64 frameBytes;
          rw [show BitVec.ofInt 64 frameBytes = BitVec.ofNat 64 frameBytes from rfl, BitVec.sub_add_cancel])
      trivial trivial trivial trivial
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0 (wf_one hfr.1 hfr.2) hm fun s0 hm0 hc0 ↦ ?_
  have hb : Body m0 s0.data := Frame.of_entry hs hFrame hm0 rfl (by native_decide)
    (by intro r hr hn; cases r <;> simp_all [calleeRegs, slots] <;> rfl) (by native_decide)
  have h19 : s0.data.regs.X19 = m0.regs.X0 := UInt64.toBitVec_inj.mp (hm0.regs .X19 (.reg .X0) rfl)
  have h20 : s0.data.regs.X20 = m0.regs.X1 := UInt64.toBitVec_inj.mp (hm0.regs .X20 (.reg .X1) rfl)
  have h22 : s0.data.regs.X22.toBitVec = fb m0 + BitVec.ofNat 64 powOff := hm0.regs .X22 (.ptr 0 powOff) rfl
  have h0 : s0.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 powOff := hm0.regs .X0 (.ptr 0 powOff) rfl
  have h2 : s0.data.regs.X2.toNat = 576 :=
    (UInt64.toNat_toBitVec _).symm.trans (congrArg BitVec.toNat (hm0.regs .X2 (.lit 576) rfl))
  refine memset_local hmemset h hc0 hb (o := powOff) (n := 576) (by native_decide) h0 h2 fun s1 hc1 hb1 hsv _ ↦ ?_
  refine powers_call hp hpow h (by simpa [b0_length, b0Length, entryOffset, b0Offset, b1Offset] using hc1) hb1
    ((hsv.1 .X20 rfl).trans h20) fun s2 hc2 hb2 hpw r19 r22 r21 ↦ ?_
  have h22' : s2.data.regs.X22.toBitVec = fb m0 + BitVec.ofNat 64 powOff :=
    (congrArg UInt64.toBitVec (r22.trans (hsv.1 .X22 rfl))).trans h22
  refine prepare hp hmemset h hc2 hb2 hpw (r19.trans ((hsv.1 .X19 rfl).trans h19)) h22' r21 fun s3 hc3 hi ↦ ?_
  exact (outer_loop hp h hc3 hi).bind fun s4 ⟨hc4, hi4⟩ ↦ finish hp hmemcpy h hc4 hi4

end

end NativeRustcVmArm.KeccakGkr.InstanceWeights
