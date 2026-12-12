module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Check.Base

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Check

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Arrays NativeVm.Model
open NativeRustcVm (Region EWsAt WordAt)
open NativeRustcVm.KeccakGkr (off ClaimAt claimBytes muOff pointOff outBytes slicesOff)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- A caller-owned region, fully mapped and apart from the opening's stack. -/
structure External (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop where
  ok : Region.Ok m0.dmem ⟨b, n⟩
  apart : Apart b n (stackBelow m0 keccakOpenStack) keccakOpenStack

/-- The portion of an external array read by a check call. -/
structure Source (m0 orig : MachineData) (b : BitVec 64) (xs : Array EW) : Prop where
  ext : External m0 b (16 * xs.size)
  atBase : EWsAt orig.dmem b xs.toList

end

public section

variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 orig m : MachineData} {b : BitVec 64} {xs : Array EW}

omit [Labels] in
theorem External.sub {n o k : Nat} (h : External m0 b n) (ho : o < n) (hle : o + k ≤ n) :
    External m0 (off b o) k := by
  refine ⟨sub_ok h.ok hle, ?_⟩
  have hap := h.apart
  have hn : b.toNat + n ≤ 2 ^ 64 := h.ok.2
  unfold Apart at hap ⊢
  rw [show (off b o).toNat = b.toNat + o from NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

omit [Labels] in
theorem Source.args {p len : UInt64} {n : Nat} (h : Source m0 orig b xs)
    (hS : StackOk m0 keccakOpenStack) (hb : Body m0 m) (hs : Stable m0 orig m)
    (hle : 272 + n ≤ keccakOpenStack) (hp : p.toBitVec = b) (hn : len.toNat = xs.size) :
    SliceOk m p len n ∧ slice m p len = xs := by
  refine ⟨?_, slice_eq ?_ hp hn⟩
  · unfold SliceOk Readable OffStack
    rw [hp, hn]
    exact ⟨⟨Mapped.kept' h.ext.ok.1 hb.kept, h.ext.ok.2⟩, hb.apart_callee hS hle h.ext.apart⟩
  · refine keep_bytes hS hs h.ext.apart h.ext.ok.2 (o := 0) ?_
      (NativeRustcVm.addr_add_zero _).symm h.atBase
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, Nat.zero_add]

theorem external_out (h : KeccakOpenPre a s inst first claim iw m0) : External m0 (oA m0) outBytes := by
  have hr : (⟨oA m0, outBytes⟩ : Region) ∈ wsOf m0 := mem_out
  exact ⟨Areas.ok (r := ⟨oA m0, outBytes⟩) (pre_areas h) (.inl hr),
    Areas.apart_stack (w := ⟨oA m0, outBytes⟩) (pre_areas h) hr⟩

theorem external_rows (h : KeccakOpenPre a s inst first claim iw m0) :
    External m0 (inRowA m0) (16 * 128) := by
  have hr : ewsRegion (inRowA m0) 128 ∈ wsOf m0 := mem_rows
  exact ⟨Areas.ok (r := ewsRegion (inRowA m0) 128) (pre_areas h) (.inl hr),
    Areas.apart_stack (w := ewsRegion (inRowA m0) 128) (pre_areas h) hr⟩

theorem external_claim (h : KeccakOpenPre a s inst first claim iw m0) :
    External m0 m0.regs.X4.toBitVec claimBytes := by
  have hr : (⟨m0.regs.X4.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp
  exact ⟨Areas.ok (pre_areas h) (.inr hr), (Areas.stack_rs (pre_areas h) hr).symm⟩

theorem claim_words (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 orig) :
    WordAt orig.dmem (off m0.regs.X4.toBitVec 16) 16 ∧
      EWsAt orig.dmem (off m0.regs.X4.toBitVec 24) claim.mu.toList ∧
      EWsAt orig.dmem (off m0.regs.X4.toBitVec 288) claim.point.toList := by
  have h' := h
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, hmu, _, hpt, _, _, _, _, _⟩ := h'
  have hr : (⟨m0.regs.X4.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp
  have hw := hc.2.1.2.1
  rw [Array.length_toList, hmu] at hw
  refine ⟨hb.bytesAt (pre_areas h) h.1 hr (o := 16) ?_ hw,
    hb.bytesAt (pre_areas h) h.1 hr (o := 24) ?_ ?_,
    hb.bytesAt (pre_areas h) h.1 hr (o := 288) ?_ ?_⟩
  · rw [NativeRustcVm.length_wordBytes]; exact (by decide : 16 + 8 ≤ 768)
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hmu]
    exact (by decide : 24 + 16 * 16 ≤ 768)
  · change EWsAt m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 (muOff + 8)) claim.mu.toList
    rw [← NativeRustcVm.addr_add_add]
    exact hc.2.1.2.2
  · have hcsize : claim.point.toList.length ≤ 30 := hc.2.2.1
    rw [NativeRustcVm.length_ewsBytes]
    change 288 + 16 * claim.point.toList.length ≤ 768
    omega
  · change EWsAt m0.dmem (m0.regs.X4.toBitVec + BitVec.ofNat 64 (pointOff + 8)) claim.point.toList
    rw [← NativeRustcVm.addr_add_add]
    exact hc.2.2.2.2

theorem instance_source (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 orig) :
    Source m0 orig m0.regs.X1.toBitVec inst := by
  have h' := h
  obtain ⟨_, _, _, _, _, _, _, hi, _⟩ := h'
  have hr : ewsRegion m0.regs.X1.toBitVec inst.size ∈ rsOf a inst.size m0 := by simp
  refine ⟨⟨Areas.ok (pre_areas h) (.inr hr), (Areas.stack_rs (pre_areas h) hr).symm⟩, ?_⟩
  have hi' : EWsAt m0.dmem (off m0.regs.X1.toBitVec 0) inst.toList := by
    simpa only [off, NativeRustcVm.addr_add_zero] using hi
  have ho : off m0.regs.X1.toBitVec 0 = m0.regs.X1.toBitVec := NativeRustcVm.addr_add_zero _
  rw [← ho]
  refine hb.bytesAt (pre_areas h) h.1 hr (o := 0) ?_ hi'
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, Nat.zero_add]; rfl

theorem Stable.data (h : KeccakOpenPre a s inst first claim iw m0) (hs : Stable m0 orig m)
    {t : TState} {p sl : Array EW} {gamma value : EW} (hd : DataAt a m0 t p sl gamma value orig) :
    DataAt a m0 t p sl gamma value m := by
  have ha := pre_areas h
  have hstack := noWrap_stackBelow h.1
  refine hd.keep h hs.kept hs.same (fun o i ho hi ↦ frame_not_below h.1 ?_)
    (fun q hq hq' ↦ NativeRustcVm.Apart.not_inRange (Areas.apart_stack ha mem_ts)
      (Areas.ok ha (.inl mem_ts)).2 hstack hq hq'.1)
    (fun q hq hq' ↦ NativeRustcVm.Apart.not_inRange (external_out h).apart (external_out h).ok.2 hstack hq hq'.1)
    (fun q hq hq' ↦ NativeRustcVm.Apart.not_inRange (Areas.stack_rs ha (r := a) (by simp)).symm
      (Areas.ok (r := a) ha (.inr (by simp))).2 hstack hq hq'.1)
  have hoff : ∀ o ∈ ([16, 24, 32, 40, 48, 56, 88, 96, 104, 112, 128, 136, 144] : List Nat),
      o ≤ 144 := by decide
  have := hoff o ho
  omega

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Check
