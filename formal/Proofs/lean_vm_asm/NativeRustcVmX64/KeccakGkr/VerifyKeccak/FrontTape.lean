module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontRun
public import NativeRustcVm.Transcript.Update

/-! Read-only slices and local transcript outputs in the Keccak frame. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVmX64.Layout.BuildFrame NativeVm.Model
open NativeRustcVm (Region WordAt BytesAt InAny)
open NativeRustcVm.Transcript (off off_add off_zero toNat_off tstateBytes TStateAt)

public section

variable [Labels] {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW} {n o : Nat}

abbrev tRegion (m : MachineData) : Region := ⟨reg m .rdi, tstateBytes⟩
abbrev sRegion (m : MachineData) : Region := ⟨keccakScratch m, NativeRustcVm.KeccakGkr.scratchBytes⟩

omit [Labels] in
theorem transcript_mem : tRegion m ∈ frontWrites m := by simp [tRegion, keccakWrites]
omit [Labels] in
theorem scratch_mem : sRegion m ∈ frontWrites m := by simp [sRegion, keccakWrites]
theorem proof_mem : a ∈ outerReads m a inst values := by simp [outerReads]
theorem rc_mem : rcRegion ∈ outerReads m a inst values := by simp [outerReads, keccakTables]

theorem extStack (g : CallGeometry (s := s) m d a inst values n o) {r : Region}
    (hr : r ∈ frontWrites m ∨ r ∈ outerReads m a inst values) :
    NativeRustcVm.Apart (stackBelow d n) (n + 8) r.addr r.size := by
  have hA := outer_areas g.outer
  apply within_apart g.stackWithin (within_self r)
  exact hr.elim (fun h ↦ NativeRustcVm.Apart.symm (Areas.apart_stack hA h)) (Areas.stack_read hA)

theorem extOk (g : CallGeometry (s := s) m d a inst values n o) {r : Region}
    (hr : r ∈ frontWrites m ∨ r ∈ outerReads m a inst values) : r.Ok d.dmem :=
  g.parentOk (List.mem_cons_of_mem _ (List.mem_append.mpr hr))

theorem localOk (g : CallGeometry (s := s) m d a inst values n o) {j k : Nat}
    (hj : o + 8 ≤ j) (hk : j + k ≤ frameSize + 8) (hp : 0 < k) : (fLocal m j k).Ok d.dmem :=
  within_ok (g.localRegion hj hk hp).1 (g.parentOk List.mem_cons_self)

omit [Labels] in
theorem localBelowSlots (h : StackOk m verifyKeccakStack) {j k : Nat} (hk : j + k ≤ 3616) :
    Within (fLocal m j k) (fLocal m 0 3616) := by
  have hN : (frontBase m).toNat + 3672 ≤ 2 ^ 64 := frontNoWrap h
  change (off (frontBase m) 0).toNat ≤ (off (frontBase m) j).toNat ∧
    (off (frontBase m) j).toNat + k ≤ (off (frontBase m) 0).toNat + 3616
  rw [off_zero, toNat_off (by omega)]
  exact ⟨by omega, by omega⟩

/-- Transcript and its proof data satisfy the callee's footprint. -/
theorem tapeOk (g : CallGeometry (s := s) m d a inst values n o) : TStateOk d (reg m .rdi) a n :=
  ⟨NativeRustcVm.Apart.symm (extStack g (.inl transcript_mem)),
    NativeRustcVm.Apart.symm (extStack g (.inr proof_mem)),
    Areas.apart_read (outer_areas g.outer) transcript_mem rc_mem⟩

theorem tapeOut (g : CallGeometry (s := s) m d a inst values n o) {j k : Nat}
    (hj : o + 8 ≤ j) (hk : j + k ≤ frameSize + 8) (hp : 0 < k) :
    OutOk d (reg m .rdi) a (off (frontBase m) j) k n := by
  obtain ⟨hw, hn⟩ := localOk g hj hk hp
  have hA := outer_areas g.outer
  have ⟨hl, ha⟩ := g.localRegion hj hk hp
  exact ⟨hw, hn,
    within_apart hl (within_self (tRegion m)) (NativeRustcVm.Apart.symm (Areas.apart_stack hA transcript_mem)),
    within_apart hl (within_self a) (Areas.stack_read hA proof_mem),
    NativeRustcVm.Apart.symm ha, within_apart hl (within_self rcRegion) (Areas.stack_read hA rc_mem)⟩

theorem tapeOutGot (g : CallGeometry (s := s) m d a inst values n o) {j k : Nat}
    (hj : o + 8 ≤ j) (hk : j + k ≤ frameSize + 8) (hp : 0 < k) :
    GotAt d n [(reg m .rdi, tstateBytes), (a.addr, a.size), (off (frontBase m) j, k), (rcAddr, 192)] ["memcpy"] := by
  refine (g.got [tRegion m, a, fLocal m j k, rcRegion] ?_).symbols (by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, .tail _ (List.mem_append_left _ transcript_mem), within_self _⟩
  · exact ⟨_, .tail _ (List.mem_append_right _ proof_mem), within_self _⟩
  · exact ⟨_, List.mem_cons_self, (g.localRegion hj hk hp).1⟩
  · exact ⟨_, .tail _ (List.mem_append_right _ rc_mem), within_self _⟩

/-- Preserve a byte range across one call when the callee's stack and outputs miss it. -/
theorem callSame (g : CallGeometry (s := s) m d a inst values n o) {ws : List Region} {r : Region}
    (hx : Writes d d' n ws) (hr : NativeRustcVm.NoWrap r.addr r.size)
    (hs : NativeRustcVm.Apart r.addr r.size (stackBelow d n) (n + 8))
    (ho : ∀ w ∈ ws, NativeRustcVm.NoWrap w.addr w.size ∧ NativeRustcVm.Apart r.addr r.size w.addr w.size) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem r.addr r.size := by
  intro j hj
  apply hx
  intro hh
  obtain ⟨w, hw, hq⟩ := hh
  rcases List.mem_cons.mp hw with rfl | hw
  · exact NativeRustcVm.Apart.not_inRange_add hs hr (noWrap_stackBelow g.stack) hj
      (inRange_mono' hq (show n ≤ n + 8 by omega))
  · exact NativeRustcVm.Apart.not_inRange_add (ho w hw).2 hr (ho w hw).1 hj hq

/-- A call that writes outside the transcript and proof area preserves the transcript state. -/
theorem tapeKeep (g : CallGeometry (s := s) m d a inst values n o) {tr : TState} {ws : List Region}
    (htr : TStateAt d.dmem (reg m .rdi) a tr) (hsv : Saved d d') (hw : Writes d d' n ws)
    (hout : ∀ r ∈ ws, NativeRustcVm.NoWrap r.addr r.size ∧
      NativeRustcVm.Apart r.addr r.size (reg m .rdi) tstateBytes ∧ NativeRustcVm.Apart r.addr r.size a.addr a.size) :
    TStateAt d'.dmem (reg m .rdi) a tr := by
  have ht := (extOk g (.inl transcript_mem)).2
  have ha := (extOk g (.inr proof_mem)).2
  refine htr.frame hsv.2 (fun q hq ↦ ?_) hw
  obtain ⟨r, hr, hq⟩ := hq
  rcases List.mem_cons.mp hr with rfl | hr
  · have hs := noWrap_stackBelow g.stack
    have hin := inRange_mono' hq (show n ≤ n + 8 by omega)
    exact ⟨NativeRustcVm.Apart.not_inRange (extStack g (.inl transcript_mem)) hs ht hin,
      NativeRustcVm.Apart.not_inRange (extStack g (.inr proof_mem)) hs ha hin⟩
  · obtain ⟨hn, ht', ha'⟩ := hout r hr
    exact ⟨NativeRustcVm.Apart.not_inRange ht' hn ht hq, NativeRustcVm.Apart.not_inRange ha' hn ha hq⟩

/-- A squeeze into the region `r` changes only the transcript's sponge. -/
theorem tapeSqueeze (g : CallGeometry (s := s) m d a inst values n o) {tr : TState} {r : Region}
    (htr : TStateAt d.dmem (reg m .rdi) a tr) (hsv : Saved d d')
    (hw : NativeRustcVm.SameOutside d.dmem d'.dmem (fun q ↦ NativeRustcVm.InRange r.addr r.size q ∨
      NativeRustcVm.InRange (reg m .rdi) NativeRustcVm.Transcript.spongeBytes q ∨
        NativeRustcVm.InRange (stackBelow d n) n q))
    (hout : NativeRustcVm.NoWrap r.addr r.size ∧
      NativeRustcVm.Apart r.addr r.size (reg m .rdi) tstateBytes ∧ NativeRustcVm.Apart r.addr r.size a.addr a.size)
    {sp} (hsp : NativeRustcVm.Transcript.SpongeAt d'.dmem (reg m .rdi) sp) :
    TStateAt d'.dmem (reg m .rdi) a { tr with sponge := sp } := by
  have ht := (extOk g (.inl transcript_mem)).2
  have ha := (extOk g (.inr proof_mem)).2
  refine htr.with_sponge hsv.2 (R := fun q ↦ NativeRustcVm.InRange r.addr r.size q ∨
      NativeRustcVm.InRange (stackBelow d n) n q) (fun q hq ↦ ?_) (fun q hq ↦ hw q ?_) hsp
  · rcases hq with hq | hq
    · exact ⟨NativeRustcVm.Apart.not_inRange hout.2.1 hout.1 ht hq,
        NativeRustcVm.Apart.not_inRange hout.2.2 hout.1 ha hq⟩
    · have hs := noWrap_stackBelow g.stack
      have hin := inRange_mono' hq (show n ≤ n + 8 by omega)
      exact ⟨NativeRustcVm.Apart.not_inRange (extStack g (.inl transcript_mem)) hs ht hin,
        NativeRustcVm.Apart.not_inRange (extStack g (.inr proof_mem)) hs ha hin⟩
  · rintro (h | h | h)
    · exact hq (.inr (.inl h))
    · obtain ⟨j, hj, hj', he⟩ := NativeRustcVm.Transcript.touch_of_inRange (o := 0)
        (n := NativeRustcVm.Transcript.spongeBytes) htr.footprint.1.2 (by change 368 ≤ 728; native_decide)
        (by rwa [NativeRustcVm.Transcript.off_zero])
      exact hq (.inl ⟨j, hj, hj'.2, he⟩)
    · exact hq (.inr (.inr h))

omit [Labels] in
/-- Source data as the slice argument passed to an array function. -/
theorem readSlice {xs : Array EW} {d : MachineData} {p k : BitVec 64}
    (hn : k.toNat = xs.size) (hx : NativeRustcVm.EWsAt d.dmem p xs.toList) : slice d p k = xs := by
  have hh := NativeRustcVm.ewsOf_of_ewsAt hx
  rw [Array.length_toList] at hh
  simp only [slice, hn, hh, Array.toArray_toList]

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak
