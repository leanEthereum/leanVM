module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Base

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVm (Region EWsAt WordAt EWAt)
open NativeRustcVm.Transcript (tstateBytes)
open NativeRustcVm.KeccakGkr (off claimBytes muOff pointOff outBytes slicesOff rowsOff)
open LeanVM.Protocol.Verifier

set_option linter.concreteInstances false

@[expose] public section

structure External (m : MachineData) (b : BitVec 64) (n : Nat) : Prop where
  ok : Region.Ok m.dmem ⟨b, n⟩
  apart : OffStack m b n N

structure Source (m orig : MachineData) (b : BitVec 64) (xs : Array EW) : Prop where
  ext : External m b (24 * xs.size)
  atBase : EWsAt orig.dmem b xs.toList

end

public section

variable [Kraken.Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m orig st : MachineData} {gamma value : EW} {b : BitVec 64} {xs : Array EW}

omit [Kraken.Labels] in
theorem External.sub {n o k : Nat} (h : External m b n) (hle : o + k ≤ n) :
    External m (off b o) k := ⟨sub_ok h.ok hle, Whir.OffStack.sub h.apart h.ok.2 hle⟩

omit [Kraken.Labels] in
theorem External.keep {o : Nat} {n : Nat} {bs : List UInt8}
    (h : External m b n) (hS : StackOk m N) (hs : State m orig gamma value st)
    (hle : o + bs.length ≤ n) (hat : NativeRustcVm.BytesAt orig.dmem (off b o) bs) :
    NativeRustcVm.BytesAt st.dmem (off b o) bs := by
  refine NativeRustcVm.BytesAt.of_sameOutside hat hs.same fun i hi hq ↦ ?_
  change InRange _ _ (off b o + BitVec.ofNat 64 i) at hq
  rw [NativeRustcVm.addr_add_add] at hq
  exact NativeRustcVm.Apart.not_inRange_add h.apart h.ok.2 (noWrap_stackBelow hS) (by omega) hq

omit [Kraken.Labels] in
theorem Source.args {p len : UInt64} {n : Nat} (h : Source m orig b xs)
    (hS : StackOk m N) (hs : State m orig gamma value st) (hle : F + n ≤ N)
    (hp : p.toBitVec = b) (hn : len.toNat = xs.size) : SliceOk st p len n ∧ slice st p len = xs := by
  have hat : EWsAt st.dmem b xs.toList := by
    have he : off b 0 = b := NativeRustcVm.addr_add_zero _
    rw [← he]
    exact h.ext.keep hS hs (o := 0) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, Nat.zero_add])
      (he.symm ▸ h.atBase)
  refine ⟨?_, ?_⟩
  · unfold SliceOk Readable OffStack
    rw [hp, hn]
    exact ⟨⟨Mapped.kept' h.ext.ok.1 hs.body.kept, h.ext.ok.2⟩, hs.body.apart_callee hS hle h.ext.apart⟩
  · unfold slice
    rw [hp, hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt hat, Array.toArray_toList]

omit [Kraken.Labels] in
theorem Source.frameApart (h : Source m orig b xs) (hS : StackOk m N) {o : Nat} (ho : o + 24 ≤ F) :
    Apart (loc m o) 24 b (24 * xs.size) := by
  have ha := (Whir.apart_frame h.ext.apart frame_le hS.2.1).symm
  have hn : (fbA m).toNat + F ≤ 2 ^ 64 := (frame_ok hS frame_le).2.1
  change Apart (fbA m) F b (24 * xs.size) at ha
  unfold Apart at ha ⊢
  rw [Arrays.toNat_add_ofNat' (by omega)]
  omega

omit [Kraken.Labels] in
theorem ewsAt_extract {d : DataMem} {b : BitVec 64} {xs : Array EW} (h : EWsAt d b xs.toList)
    (lo hi : Nat) : EWsAt d (off b (24 * lo)) (xs.extract lo hi).toList := by
  apply ElemsAt.ewsAt
  intro j hj
  rw [Array.length_toList, Array.size_extract] at hj
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_extract,
    ite_eq_left (show j < min hi xs.size - lo from hj), ← Array.getD_eq_getD_getElem?,
    NativeRustcVm.addr_add_add, show 24 * lo + 24 * j = 24 * (lo + j) by omega]
  exact ewsAt_getD h (by omega)

theorem external_out (h : KeccakOpenPre a s inst first claim iw m) : External m (oA m) outBytes :=
  ⟨Areas.ok (r := ⟨oA m, outBytes⟩) (pre_areas h) (.inl mem_out),
    Areas.apart_stack (w := ⟨oA m, outBytes⟩) (pre_areas h) mem_out⟩

theorem external_rows (h : KeccakOpenPre a s inst first claim iw m) : External m (inRowA m) (24 * 128) := by
  exact ⟨Areas.ok (r := ewsRegion (inRowA m) 128) (pre_areas h) (.inl mem_rows),
    Areas.apart_stack (w := ewsRegion (inRowA m) 128) (pre_areas h) mem_rows⟩

theorem external_claim (h : KeccakOpenPre a s inst first claim iw m) :
    External m m.regs.X4.toBitVec claimBytes := by
  have hr : (⟨m.regs.X4.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m := by simp
  exact ⟨Areas.ok (pre_areas h) (.inr hr), (Areas.stack_rs (pre_areas h) hr).symm⟩

theorem claim_words (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m orig) :
    WordAt orig.dmem (off m.regs.X4.toBitVec muOff) 16 ∧
      EWsAt orig.dmem (off m.regs.X4.toBitVec (muOff + 8)) claim.mu.toList ∧
      EWsAt orig.dmem (off m.regs.X4.toBitVec (pointOff + 8)) claim.point.toList := by
  have h' := h
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, hmu, _, _, _, _, _, _, _⟩ := h'
  have hr : (⟨m.regs.X4.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m := by simp
  have hw := hc.2.1.2.1
  rw [Array.length_toList, hmu] at hw
  refine ⟨hb.bytesAt (pre_areas h) h.1 hr (o := muOff) ?_ hw,
    hb.bytesAt (pre_areas h) h.1 hr (o := muOff + 8) ?_ ?_,
    hb.bytesAt (pre_areas h) h.1 hr (o := pointOff + 8) ?_ ?_⟩
  · rw [NativeRustcVm.length_wordBytes]; exact (by decide : muOff + 8 ≤ claimBytes)
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hmu]
    exact (by decide : muOff + 8 + 24 * 16 ≤ claimBytes)
  · rw [← NativeRustcVm.addr_add_add]; exact hc.2.1.2.2
  · have hcsize : claim.point.toList.length ≤ 30 := hc.2.2.1
    rw [NativeRustcVm.length_ewsBytes]
    change 424 + 24 * claim.point.toList.length ≤ 1144
    omega
  · rw [← NativeRustcVm.addr_add_add]; exact hc.2.2.2.2

theorem instance_source (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m orig) :
    Source m orig m.regs.X1.toBitVec inst := by
  have hi := h.2.2.2.2.2.2.2.1
  have hr : ewsRegion m.regs.X1.toBitVec inst.size ∈ rsOf a inst.size m := by simp
  refine ⟨⟨Areas.ok (pre_areas h) (.inr hr), (Areas.stack_rs (pre_areas h) hr).symm⟩, ?_⟩
  have he : off m.regs.X1.toBitVec 0 = m.regs.X1.toBitVec := NativeRustcVm.addr_add_zero _
  rw [← he]
  refine hb.bytesAt (pre_areas h) h.1 (r := ewsRegion m.regs.X1.toBitVec inst.size) hr (o := 0)
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, Nat.zero_add]; rfl) ?_
  change EWsAt m.dmem (off m.regs.X1.toBitVec 0) inst.toList
  rwa [he]

theorem Opening.keep (h : KeccakOpenPre a s inst first claim iw m) (hs : State m orig gamma value st)
    {t : TState} {p sl : Array EW} (ha : Opening a m t p sl orig) : Opening a m t p sl st := by
  let ht : External m (tA m) tstateBytes := ⟨Areas.ok (r := ⟨tA m, tstateBytes⟩) (pre_areas h) (.inl mem_ts),
    Areas.apart_stack (w := ⟨tA m, tstateBytes⟩) (pre_areas h) mem_ts⟩
  let hr : External m a.addr a.size := ⟨Areas.ok (r := a) (pre_areas h) (by right; simp),
    (Areas.stack_rs (r := a) (pre_areas h) (by simp)).symm⟩
  have hn := noWrap_stackBelow h.1
  refine ⟨ha.ts.frame hs.kept (fun q hq ↦ ⟨?_, ?_⟩) hs.same, ?_, ha.pointSize⟩
  · intro h'
    exact NativeRustcVm.Apart.not_inRange ht.apart ht.ok.2 hn h' hq
  · intro h'
    exact NativeRustcVm.Apart.not_inRange hr.apart hr.ok.2 hn h' hq
  · obtain ⟨⟨hp0, hp1, hp2⟩, hsl, hse⟩ := ha.out
    have hout := external_out h
    have he : off (oA m) 0 = oA m := NativeRustcVm.addr_add_zero _
    refine ⟨⟨hp0, ?_, hout.keep h.1 hs ?_ hp2⟩, hsl, hout.keep h.1 hs ?_ hse⟩
    · rw [← he]
      exact hout.keep h.1 hs (by rw [NativeRustcVm.length_wordBytes]; decide) (he.symm ▸ hp1)
    · rw [NativeRustcVm.length_ewsBytes]
      change p.toList.length ≤ 36 at hp0
      change 8 + 24 * p.toList.length ≤ 2408
      omega
    · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsl]; decide

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
