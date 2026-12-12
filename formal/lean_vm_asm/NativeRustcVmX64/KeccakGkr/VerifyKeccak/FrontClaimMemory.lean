module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontRun

/-! Geometry and bounded memory transport for `first_claim` and the four copies. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (off off_add off_zero toNat_off)
open NativeRustcVm.KeccakGkr (weightsBytes scratchBytes)
open NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords keccakInputWords keccakBits)

@[expose] public section

abbrev localSlice (m : MachineData) (o n : Nat) : Region := ⟨off (frontBase m) o, n⟩
abbrev scratchSlice (m : MachineData) (o n : Nat) : Region := ⟨off (keccakScratch m) o, n⟩
abbrev claimInst (m : MachineData) (inst : Array EW) := ewsRegion (reg m .rdx) inst.size
abbrev tstateRegion (m : MachineData) : Region := ⟨reg m .rdi, NativeRustcVm.Transcript.tstateBytes⟩
abbrev claimWrites (m : MachineData) : List Region :=
  [localSlice m 232 776, scratchSlice m 0 weightsBytes]
abbrev claimReads [Labels] (m : MachineData) (inst : Array EW) : List Region :=
  [claimInst m inst, localSlice m 104 16, scratchSlice m 142336 560,
    outputWindowsRegion, localSlice m 24 32]

end

public section

variable [Labels] {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW} {n o : Nat}


omit [Labels] in
theorem localNw (h : StackOk m verifyKeccakStack) : NativeRustcVm.NoWrap (frontBase m) (frameSize + 8) :=
  frame_noWrap h (show frameSize ≤ verifyKeccakStack by decide)

omit [Labels] in
theorem localNat (h : StackOk m verifyKeccakStack) {i : Nat} (hi : i < frameSize + 8) :
    (off (frontBase m) i).toNat = (frontBase m).toNat + i :=
  toNat_off (by have := localNw h; unfold NativeRustcVm.NoWrap at this; omega)

omit [Labels] in
theorem localApart (h : StackOk m verifyKeccakStack) {i j k l : Nat}
    (hi : i < frameSize + 8) (hj : j < frameSize + 8)
    (hij : i + k ≤ j ∨ j + l ≤ i) :
    NativeRustcVm.Apart (localSlice m i k).addr k (localSlice m j l).addr l := by
  unfold NativeRustcVm.Apart
  simp only [localNat h hi, localNat h hj]
  omega

theorem scratchWithin (h : VerifyKeccakPre a s inst values m) {i k : Nat} (hi : i < scratchBytes)
    (hk : i + k ≤ scratchBytes) : Within (scratchSlice m i k) (scratchRegion m) :=
  within_off (Areas.ok (outer_areas h) (r := scratchRegion m)
    (List.mem_append_left _ (by simp [frontWrites, keccakWrites, scratchRegion]))).2 hi hk

theorem scratchApart (h : VerifyKeccakPre a s inst values m) {i j k l : Nat}
    (hi : i < scratchBytes) (hj : j < scratchBytes) (hij : i + k ≤ j ∨ j + l ≤ i) :
    NativeRustcVm.Apart (scratchSlice m i k).addr k (scratchSlice m j l).addr l := by
  have hn := (Areas.ok (outer_areas h) (r := scratchRegion m)
    (List.mem_append_left _ (by simp [frontWrites, keccakWrites, scratchRegion]))).2
  change (keccakScratch m).toNat + scratchBytes ≤ 2 ^ 64 at hn
  unfold NativeRustcVm.Apart
  simp only [toNat_off (b := keccakScratch m) (j := i) (by omega),
    toNat_off (b := keccakScratch m) (j := j) (by omega)]
  omega

omit [Labels] in
theorem localUnder {cap i k : Nat} (h : StackOk m verifyKeccakStack)
    (hc : cap ≤ frameSize + 8) (hi : i < cap) (hk : i + k ≤ cap) :
    Within (localSlice m i k) (localSlice m 0 cap) := by
  rw [show (localSlice m 0 cap) = ⟨frontBase m, cap⟩ by simp]
  exact within_off (NativeRustcVm.NoWrap.mono (localNw h) hc) hi hk

theorem stackOuterApart (g : CallGeometry (s := s) m d a inst values n o) {r : Region}
    (hr : r ∈ frontWrites m ++ outerReads m a inst values) :
    NativeRustcVm.Apart (stackBelow d n) (n + 8) r.addr r.size := by
  rcases List.mem_append.mp hr with hr | hr
  · exact within_apart g.stackWithin (within_self r) (NativeRustcVm.Apart.symm (Areas.apart_stack (outer_areas g.outer) hr))
  · exact within_apart g.stackWithin (within_self r) (Areas.stack_read (outer_areas g.outer) hr)

theorem localOuterApart (h : VerifyKeccakPre a s inst values m) {i k : Nat}
    (hi : i < frameSize + 8) (hk : i + k ≤ frameSize + 8) {r : Region}
    (hr : r ∈ frontWrites m ++ outerReads m a inst values) :
    NativeRustcVm.Apart (localSlice m i k).addr k r.addr r.size := by
  rcases List.mem_append.mp hr with hr | hr
  · exact within_apart (localWithin h.1 hi hk) (within_self r) (NativeRustcVm.Apart.symm (Areas.apart_stack (outer_areas h) hr))
  · exact within_apart (localWithin h.1 hi hk) (within_self r) (Areas.stack_read (outer_areas h) hr)

theorem scratchReadApart (h : VerifyKeccakPre a s inst values m) {i k : Nat}
    (hi : i < scratchBytes) (hk : i + k ≤ scratchBytes) {r : Region}
    (hr : r ∈ outerReads m a inst values) : NativeRustcVm.Apart (scratchSlice m i k).addr k r.addr r.size :=
  within_apart (scratchWithin h hi hk) (within_self r)
    (Areas.apart_read (outer_areas h) (w := scratchRegion m) (by simp [frontWrites, keccakWrites, scratchRegion]) hr)

omit [Labels] in
theorem same_of_apart {r p : Region} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem p.Holds)
    (hr : NativeRustcVm.NoWrap r.addr r.size) (hp : NativeRustcVm.NoWrap p.addr p.size)
    (ha : NativeRustcVm.Apart r.addr r.size p.addr p.size) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem r.addr r.size :=
  NativeRustcVm.Layout.Same.of_sameOutside hs (fun _ hj ↦ fun h ↦ ha.not_inRange_add hr hp hj h)

theorem writesMiss (g : CallGeometry (s := s) m d a inst values n o) {ws : List Region}
    (h : Writes d d' n ws) {r : Region} (hr : r.Ok d.dmem)
    (hst : NativeRustcVm.Apart (stackBelow d n) (n + 8) r.addr r.size)
    (ha : ∀ w ∈ ws, w.Ok d.dmem ∧ NativeRustcVm.Apart w.addr w.size r.addr r.size) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem r.addr r.size := by
  refine NativeRustcVm.Layout.Same.of_sameOutside h fun j hj hh ↦ ?_
  obtain ⟨w, hw, hq⟩ := hh
  rcases List.mem_cons.mp hw with rfl | hw
  · exact (NativeRustcVm.Apart.symm hst).not_inRange_add hr.2 (frame_noWrap g.stack le_rfl) hj
      (inRange_mono' hq (show n ≤ n + 8 by omega))
  · obtain ⟨hw, haw⟩ := ha w hw
    exact (NativeRustcVm.Apart.symm haw).not_inRange_add hr.2 hw.2 hj hq

theorem claimParents (h : VerifyKeccakPre a s inst values m) :
    ∀ r ∈ claimWrites m ++ claimReads m inst,
      ∃ p ∈ outerStack m :: frontWrites m ++ outerReads m a inst values, Within r p := by
  intro r hr
  simp only [claimWrites, claimReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨_, by simp, localWithin h.1 (by decide) (by decide)⟩
  · exact ⟨scratchRegion m, by simp [frontWrites, keccakWrites, outerReads], scratchWithin h (by decide) (by decide)⟩
  · exact ⟨_, by simp [outerReads], within_self _⟩
  · exact ⟨_, by simp, localWithin h.1 (by decide) (by decide)⟩
  · exact ⟨scratchRegion m, by simp [frontWrites, keccakWrites, outerReads], scratchWithin h (by decide) (by decide)⟩
  · exact ⟨_, by simp [outerReads, keccakTables], within_self _⟩
  · exact ⟨_, by simp, localWithin h.1 (by decide) (by decide)⟩

theorem claimAreas (g : CallGeometry (s := s) m d a inst values firstClaimStack 16) :
    Areas d firstClaimStack (claimWrites m) (claimReads m inst) := by
  have h := g.outer
  apply g.areas (claimParents h)
  · refine .cons (fun r hr ↦ ?_) (.cons (by simp) .nil)
    simp only [List.mem_singleton] at hr
    subst r
    exact within_apart (within_self _) (scratchWithin h (by decide) (by decide))
      (localOuterApart h (by decide) (by decide) (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))
  · intro r hr
    simp only [claimWrites, claimReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    · exact (g.localRegion (j := 232) (k := 776) (by decide) (by decide) (by decide)).2
    · exact within_apart (within_self (stackRegion d firstClaimStack))
        (scratchWithin h (i := 0) (k := weightsBytes) (by decide) (by decide))
        (stackOuterApart g (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))
    · exact stackOuterApart g (by simp [outerReads])
    · exact (g.localRegion (j := 104) (k := 16) (by decide) (by decide) (by decide)).2
    · exact within_apart (within_self (stackRegion d firstClaimStack))
        (scratchWithin h (i := 142336) (k := 560) (by decide) (by decide))
        (stackOuterApart g (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))
    · exact stackOuterApart g (by simp [outerReads, keccakTables])
    · exact (g.localRegion (j := 24) (k := 32) (by decide) (by decide) (by decide)).2
  · intro w hw r hr
    simp only [claimWrites, claimReads, List.mem_cons, List.not_mem_nil, or_false] at hw hr
    rcases hw with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact localOuterApart h (by decide) (by decide) (by simp [outerReads])
    · exact localApart h.1 (by decide) (by decide) (by decide)
    · exact within_apart (within_self _) (scratchWithin h (by decide) (by decide))
        (localOuterApart h (by decide) (by decide) (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))
    · exact localOuterApart h (by decide) (by decide) (by simp [outerReads, keccakTables])
    · exact localApart h.1 (by decide) (by decide) (by decide)
    · exact scratchReadApart h (by decide) (by decide) (by simp [outerReads])
    · apply NativeRustcVm.Apart.symm
      exact within_apart (within_self (localSlice m 104 16))
        (scratchWithin h (i := 0) (k := weightsBytes) (by decide) (by decide))
        (localOuterApart h (by decide) (by decide) (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))
    · exact scratchApart h (by decide) (by decide) (by decide)
    · exact scratchReadApart h (by decide) (by decide) (by simp [outerReads, keccakTables])
    · apply NativeRustcVm.Apart.symm
      exact within_apart (within_self (localSlice m 24 32))
        (scratchWithin h (i := 0) (k := weightsBytes) (by decide) (by decide))
        (localOuterApart h (by decide) (by decide) (r := scratchRegion m) (by simp [frontWrites, keccakWrites]))

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
