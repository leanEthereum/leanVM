module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Exec
public import NativeRustcVmX64.KeccakGkr.Common

/-!
# The slot proof's regions and frame

The caller's row and the stack are the only writable regions. The point, weights and slot
coefficients stay available from the input memory. The frame holds the equality table and the
cursors that survive field multiplication calls.
-/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt EWAt EWsAt)
open NativeRustcVm.Transcript (off off_off off_zero toNat_off inRange_off_self
  inRange_iff' not_inRange_of_apart)

@[expose] public section

abbrev ptA (m : MachineData) := reg m .rdi
abbrev wA (m : MachineData) := reg m .rdx
abbrev slA (m : MachineData) := reg m .rcx
abbrev rowA (m : MachineData) := reg m .r9
abbrev fb (m : MachineData) := stackBelow m frameBytes

abbrev FWord (m0 d : MachineData) (o : Nat) (v : BitVec 64) : Prop :=
  WordAt d.dmem (off (fb m0) o) (UInt64.ofBitVec v)

abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (rowA m0) 1536 q ∨
    NativeRustcVm.InRange (stackBelow m0 slotWeightsStack) slotWeightsStack q

structure PreOk (m0 : MachineData) (segment weights slots : Array EW) : Prop where
  st : StackOk m0 slotWeightsStack
  segSize : segment.size = 1
  segArg : (reg m0 .rsi).toNat = segment.size
  weightSize : weights.size = 1600
  slotArg : (reg m0 .r8).toNat = slots.size
  slotSize : slots.size = 25 ∨ slots.size = 50
  point : EWsAt m0.dmem (ptA m0) segment.toList
  weightsAt : EWsAt m0.dmem (wA m0) weights.toList
  slotsAt : EWsAt m0.dmem (slA m0) slots.toList
  row : Region.Ok m0.dmem ⟨rowA m0, 1536⟩
  pointOk : Region.Ok m0.dmem ⟨ptA m0, 24 * segment.size⟩
  weightsOk : Region.Ok m0.dmem ⟨wA m0, 38400⟩
  slotsOk : Region.Ok m0.dmem ⟨slA m0, 24 * slots.size⟩
  rowStack : NativeRustcVm.Apart (rowA m0) 1536 (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8)
  pointStack : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8)
    (ptA m0) (24 * segment.size)
  weightStack : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) (wA m0) 38400
  slotStack : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8)
    (slA m0) (24 * slots.size)
  rowWeight : NativeRustcVm.Apart (rowA m0) 1536 (wA m0) 38400
  rowSlot : NativeRustcVm.Apart (rowA m0) 1536 (slA m0) (24 * slots.size)

structure Ctx (m0 : MachineData) (o : Nat) (d : MachineData) : Prop where
  frame : Frame m0 frameBytes savedSlots o d
  outside : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)

end

public section

variable {m0 d d' : MachineData} {segment weights slots : Array EW}

theorem preOk (h : SlotWeightsPre segment weights slots m0) : PreOk m0 segment weights slots := by
  obtain ⟨hst, hsa, hss, hws, hla, hls, hp, hw, hl, hA⟩ := h
  have hrow : ewsRegion (rowA m0) LeanVM.Protocol.Verifier.kBits ∈
      [ewsRegion (rowA m0) LeanVM.Protocol.Verifier.kBits] := List.mem_cons_self
  have hpoint : ewsRegion (ptA m0) segment.size ∈
      [ewsRegion (ptA m0) segment.size, ⟨wA m0, NativeRustcVm.KeccakGkr.weightsBytes⟩,
        ewsRegion (slA m0) slots.size] := List.mem_cons_self
  have hweights : (⟨wA m0, NativeRustcVm.KeccakGkr.weightsBytes⟩ : Region) ∈
      [ewsRegion (ptA m0) segment.size, ⟨wA m0, NativeRustcVm.KeccakGkr.weightsBytes⟩,
        ewsRegion (slA m0) slots.size] := List.mem_cons_of_mem _ List.mem_cons_self
  have hslots : ewsRegion (slA m0) slots.size ∈
      [ewsRegion (ptA m0) segment.size, ⟨wA m0, NativeRustcVm.KeccakGkr.weightsBytes⟩,
        ewsRegion (slA m0) slots.size] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨hst, hss, hsa.symm, hws, hla.symm, hls, hp, hw, hl,
    Areas.ok hA (List.mem_append_left _ hrow), Areas.ok hA (List.mem_append_right _ hpoint),
    Areas.ok hA (List.mem_append_right _ hweights), Areas.ok hA (List.mem_append_right _ hslots),
    Areas.apart_stack hA hrow, Areas.stack_read hA hpoint, Areas.stack_read hA hweights,
    Areas.stack_read hA hslots, Areas.apart_read hA hrow hweights, Areas.apart_read hA hrow hslots⟩

theorem frame_le : frameBytes ≤ slotWeightsStack := by decide

theorem frame_in_stack (h : PreOk m0 segment weights slots) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (fb m0) frameBytes q) :
    NativeRustcVm.InRange (stackBelow m0 slotWeightsStack) slotWeightsStack q :=
  inRange_frame_stack h.st.2.1 h.st.1 frame_le hq

theorem frame_ok (h : PreOk m0 segment weights slots) (hk : Kept m0.dmem d.dmem) :
    NativeRustcVm.Mapped d.dmem (fb m0) 360 ∧ NativeRustcVm.NoWrap (fb m0) 360 :=
  ⟨NativeRustcVm.Transcript.Mapped.keeps (frame_mapped h.st frame_le) hk, frame_noWrap h.st frame_le⟩

theorem wf (h : PreOk m0 segment weights slots) (hk : Kept m0.dmem d.dmem)
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hr : ∀ x ∈ rest, NativeRustcVm.Mapped d.dmem x.1 x.2 ∧ NativeRustcVm.NoWrap x.1 x.2)
    (ha : ((fb m0, 360) :: rest).Pairwise fun x y ↦ NativeRustcVm.Apart x.1 x.2 y.1 y.2) :
    (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).WF := frame_wf (frame_ok h hk) hr ha

theorem wf_frame (h : PreOk m0 segment weights slots) (hk : Kept m0.dmem d.dmem) {ret : BitVec 64} :
    (frameEnv m0 d frameBytes [] (fun _ ↦ 0) ret).WF := wf h hk (by simp) (by simp)

theorem match_body [Kraken.Labels] (hf : Frame m0 frameBytes savedSlots 8 d) {ret : BitVec 64} :
    Match (frameEnv m0 d frameBytes [] (fun _ ↦ 0) ret) bodyS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial

theorem Ctx.step {o o' : Nat} (h : Ctx m0 o d) (hf : Frame m0 frameBytes savedSlots o' d')
    {W : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → Out m0 q) :
    Ctx m0 o' d' := ⟨hf, fun q hq ↦ (hs q (fun hw ↦ hq (hW q hw))).trans (h.outside q hq)⟩

theorem Ctx.of_block [Kraken.Labels] {o o' : Nat} (h : PreOk m0 segment weights slots)
    (hc : Ctx m0 o d) {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState}
    (hwf : (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret) s d')
    (hmid : MidOk frameBytes o' savedSlots s = true)
    (hw : ∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) : Ctx m0 o' d' :=
  hc.step (hc.frame.of_block hwf hm hmid slots_le) (sameOutside_low hwf hm rfl (by decide) hw)
    (fun _ hq ↦ Or.inr (frame_in_stack h hq))

theorem Ctx.of_pure [Kraken.Labels] {o o' : Nat} (hc : Ctx m0 o d)
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState}
    (hwf : (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret) s d')
    (hmid : MidOk frameBytes o' savedSlots s = true) (hmem : s.mem = []) : Ctx m0 o' d' :=
  ⟨hc.frame.of_block hwf hm hmid slots_le, hm.dmem_eq hwf hmem ▸ hc.outside⟩

theorem frame_reg [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} (r : Reg64) :
    (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).regs r = reg d r := rfl

theorem matchedReg [Kraken.Labels] {env : Env} {s : SState} (hm : Match env s d')
    {r : Reg64} {v : Sym} (h : s.reg r = some v) : reg d' r = v.eval env :=
  hm.regs _ _ h

theorem fw_read [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {o : Nat} {v : BitVec 64} (h : FWord m0 d o v) :
    (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).load 0 o 8 = v := by
  rw [load_of_wordAt h, UInt64.toBitVec_ofBitVec]

theorem fw_write [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {s : SState} {o : Nat} {v : Sym}
    (hm : Match (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret) s d')
    (ho : o + 8 ≤ 360) (hw : WordSet s 0 o v) :
    FWord m0 d' o (v.eval (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret)) :=
  wordAt_write hm rfl ho hw

theorem fw_keep [Kraken.Labels] {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {s : SState} {o : Nat} {v : BitVec 64}
    (hwf : (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret) s d')
    (hin : writesIn s = true) (ho : o + 8 ≤ frameBytes + 8) (h : FWord m0 d o v)
    (hmiss : ∀ w ∈ s.mem, w.r = 0 → w.off + w.n ≤ o ∨ o + 8 ≤ w.off) : FWord m0 d' o v := by
  exact NativeRustcVm.Transcript.bytesAt_congr h fun i hi ↦ by
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [NativeRustcVm.Transcript.off_add]
    exact hm.get?_mem0 hwf (not_written0 hwf hm hin (by omega) fun w hw hr ↦ by
      rcases hmiss w hw hr with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega))

theorem keep_read {a : BitVec 64} {xs : Array EW} {o : Nat} (h : PreOk m0 segment weights slots)
    {n : Nat} (hlen : 24 * xs.size = n) (hnw : NativeRustcVm.NoWrap a n)
    (hr : NativeRustcVm.Apart (rowA m0) 1536 a n)
    (hs : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) a n)
    (hat : EWsAt m0.dmem a xs.toList) (hc : Ctx m0 o d) : EWsAt d.dmem a xs.toList := by
  refine NativeRustcVm.Transcript.bytesAt_congr hat fun j hj ↦ hc.outside _ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hlen] at hj
  have hq : NativeRustcVm.InRange a n (off a j) := by
    unfold NativeRustcVm.NoWrap at hnw
    exact inRange_off_self hj (by omega)
  rintro (hout | hout)
  · exact not_inRange_of_apart hr h.row.2 hnw hout hq
  · exact not_inRange_of_apart hs (noWrap_stackBelow h.st) hnw
      (inRange_mono hout (by omega)) hq

theorem row_keep_stack {f : Nat → EW} (h : PreOk m0 segment weights slots)
    (hr : ElemsAt d.dmem (rowA m0) f 64) {W : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → NativeRustcVm.InRange (stackBelow m0 slotWeightsStack) slotWeightsStack q) :
    ElemsAt d'.dmem (rowA m0) f 64 :=
  hr.keep hs (fun q hq hq' ↦ not_inRange_of_apart h.rowStack h.row.2 (noWrap_stackBelow h.st) hq
    (inRange_mono (hW q hq') (by omega))) h.row.2

theorem fw_keep_call {o : Nat} {v : BitVec 64} (h : FWord m0 d o v)
    (ho : o + 8 ≤ 360)
    {W : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem W)
    (hW : ∀ q, W q → ¬ NativeRustcVm.InRange (fb m0) 360 q) : FWord m0 d' o v := by
  refine NativeRustcVm.Transcript.bytesAt_congr h fun i hi ↦ hs _ fun hw ↦ hW _ hw ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  rw [NativeRustcVm.Transcript.off_add]
  exact inRange_off_self (by omega) (by omega)

private theorem mul_budget : frameBytes + ewMulStack ≤ slotWeightsStack := by decide

theorem mul_arg (h : PreOk m0 segment weights slots) {d : MachineData}
    (hc : Ctx m0 0 d) {p : BitVec 64} {n o : Nat}
    (hm : NativeRustcVm.Mapped d.dmem p n) (hn : NativeRustcVm.NoWrap p n)
    (ha : NativeRustcVm.Apart (stackBelow m0 slotWeightsStack) (slotWeightsStack + 8) p n)
    (ho : o + 24 ≤ n) :
    EWArgOk d (off p o) ewMulStack := by
  have hsp : rspOf d = fb m0 := by rw [hc.frame.sp, off_zero]
  have hfnw := (frame_ok h hc.frame.kept).2
  unfold NativeRustcVm.NoWrap at hn hfnw
  have h₀ : ewMulStack ≤ (fb m0).toNat := by
    rw [stackBelow_toNat (m := m0) (n := frameBytes) (frame_le.trans h.st.1)]
    have := h.st.1
    have := mul_budget
    omega
  have hpn := toNat_off (b := p) (j := o) (by omega)
  refine ⟨mapped_off hm ho, ?_, ?_⟩
  · unfold NativeRustcX64.NoWrap
    rw [hpn]
    omega
  · unfold NativeRustcVm.Apart at ha
    unfold NativeRustcX64.Apart
    rw [stackBelow_toNat h.st.1] at ha
    rw [stackBelow_toNat (by rwa [hsp]), hsp, hpn,
      stackBelow_toNat (frame_le.trans h.st.1)]
    have := mul_budget
    omega

theorem mul_arg_local (h : PreOk m0 segment weights slots) {d : MachineData}
    (hc : Ctx m0 0 d) {o : Nat} (hlo : 8 ≤ o) (hhi : o + 24 ≤ frameBytes) :
    EWArgOk d (off (fb m0) o) ewMulStack := by
  change o + 24 ≤ 352 at hhi
  have hsp : rspOf d = fb m0 := by rw [hc.frame.sp, off_zero]
  have hfnw := (frame_ok h hc.frame.kept).2
  unfold NativeRustcVm.NoWrap at hfnw
  have h₀ : ewMulStack ≤ (fb m0).toNat := by
    rw [stackBelow_toNat (m := m0) (n := frameBytes) (frame_le.trans h.st.1)]
    have := h.st.1
    have := mul_budget
    omega
  have hpn := toNat_off (b := fb m0) (j := o) (by omega)
  refine ⟨mapped_off (frame_ok h hc.frame.kept).1 (by omega), ?_, ?_⟩
  · unfold NativeRustcX64.NoWrap
    rw [hpn]
    omega
  · unfold NativeRustcX64.Apart
    rw [stackBelow_toNat (by rwa [hsp]), hsp, hpn]
    omega

abbrev MulWrite (m0 d : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (off (fb m0) 8) 24 q ∨
    NativeRustcVm.InRange (stackBelow d ewMulStack) ewMulStack q

/-- Every field product goes into the same three-word temporary above the return slot. -/
theorem call_mul [Host] {env : Env} {next : Int64} {st : MachineState}
    {R : MachineState → Prop} (h : PreOk m0 segment weights slots) (hc : Ctx m0 0 st.data)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st)
    (hout : reg st.data .rdi = off (fb m0) 8)
    (hl : EWArgOk st.data (reg st.data .rsi) ewMulStack)
    (hr : EWArgOk st.data (reg st.data .rdx) ewMulStack)
    (cont : ∀ st', st'.pc = next → Ctx m0 8 st'.data → EWMulPost st.data st'.data →
      (∀ q, MulWrite m0 st.data q → NativeRustcVm.InRange
        (stackBelow m0 slotWeightsStack) slotWeightsStack q) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = fb m0 := by rw [hc.frame.sp, off_zero]
  have houtok := mul_arg_local h hc (o := 8) (by decide) (by decide)
  refine call_then hpc hmul ⟨stackOk_callee h.st hc.frame.kept hsp mul_budget, by rwa [hout], hl, hr⟩
    fun st' hpc' hrsp hpost ↦ ?_
  have hs := hpost.2.1
  have hsv := hpost.2.2
  rw [hout] at hs
  have hW := fun q hq ↦ inRange_callee hsp h.st.2.1 h.st.1 mul_budget (q := q) hq
  have hn := (frame_ok h hc.frame.kept).2
  have hF : frameBytes = 352 := rfl
  have hBound : (fb m0).toNat + 360 ≤ 2 ^ 64 := hn
  have hkeep (j : Nat) (hj : j < 360) (hj' : j < 8 ∨ 32 ≤ j) :
      ¬ MulWrite m0 st.data (off (fb m0) j) := by
    rintro (hc | hc)
    · rw [NativeRustcVm.Transcript.inRange_off_iff (by omega) (by decide)] at hc
      omega
    · exact (hW _ hc).2 (inRange_off_self hj (by omega))
  have hf : Frame m0 frameBytes savedSlots 8 st'.data :=
    Frame.call_at hc.frame hsv hrsp hs
      (fun p hp j hj ↦ hkeep _ (by have := slots_le p hp; omega) (by have := slots_ge p hp; omega))
      (fun j hj ↦ hkeep _ (by omega) (by omega))
  have hall : ∀ q, MulWrite m0 st.data q → NativeRustcVm.InRange
      (stackBelow m0 slotWeightsStack) slotWeightsStack q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact frame_in_stack h (off_in (hn.mono (by decide)) (by decide) hq)
    · exact (hW q hq).1
  exact cont st' hpc' (hc.step hf hs fun q hq ↦ Or.inr (hall q hq)) hpost hall

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
