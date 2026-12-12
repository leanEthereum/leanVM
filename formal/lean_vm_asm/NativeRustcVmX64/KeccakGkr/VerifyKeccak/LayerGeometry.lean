module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.CallGeometry
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.LayerState
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.Exit

/-! Geometry of one `verify_layer` call in the unrolled Keccak verifier. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.KeccakGkr
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (toNat_off inRange_iff' tstateBytes)
open NativeRustcVm.Field (scaledBytes)
open NativeRustcVm.Layout (Same)

public section

abbrev runningRegion (m : MachineData) : Region := ⟨off (frontBase m) 232, claimBytes⟩
abbrev trRegion (m : MachineData) : Region := ⟨reg m .rdi, tstateBytes⟩
abbrev scaledRegion [Labels] (m : MachineData) : Region := ⟨keccakScaled m, scaledBytes⟩

abbrev layerWs [Labels] (m : MachineData) : List Region :=
  [trRegion m, runningRegion m, scratchRegion m, scaledRegion m]

abbrev layerRs [Labels] (a : Region) : List Region := [a, rcRegion, projectRegion, rhoRegion]

abbrev layerChanges [Labels] (m : MachineData) : List Region :=
  [trRegion m, runningRegion m, layerRegion (keccakScratch m), scaledRegion m]

variable [Labels] {m d d' : MachineData} {a : Region} {s : TState} {inst values : Array EW}

abbrev LayerGeometry (m d : MachineData) (a : Region) (s : TState) (inst values : Array EW) :=
  CallGeometry (s := s) m d a inst values verifyLayerStack 48

private theorem layer_read_mem {r : Region} (hr : r ∈ layerRs a) : r ∈ outerReads m a inst values := by
  simp only [layerRs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [outerReads, keccakTables]

private theorem layer_parts (g : LayerGeometry m d a s inst values) {r : Region}
    (hr : r ∈ layerWs m ++ layerRs a) :
    ∃ p ∈ outerStack m :: (frontWrites m ++ outerReads m a inst values), Within r p := by
  rw [List.mem_append] at hr
  rcases hr with hr | hr
  · simp only [layerWs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp [keccakWrites], within_self _⟩
    · exact ⟨_, List.mem_cons_self, (g.localRegion (by decide) (by decide) (by decide)).1⟩
    · exact ⟨_, by simp [keccakWrites], within_self _⟩
    · exact ⟨_, by simp [keccakWrites], within_self _⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (layer_read_mem hr)), within_self _⟩

private theorem write_under_outer (g : LayerGeometry m d a s inst values) {r : Region}
    (hr : r ∈ frontWrites m) : NativeRustcVm.Apart (stackBelow d verifyLayerStack)
      (verifyLayerStack + 8) r.addr r.size :=
  within_apart g.stackWithin (within_self r) (Apart.symm' (Areas.apart_stack (outer_areas g.outer) hr))

theorem LayerGeometry.areas (g : LayerGeometry m d a s inst values) :
    Areas d verifyLayerStack (layerWs m) (layerRs a) := by
  have ha := outer_areas g.outer
  have hloc : Within (runningRegion m) (outerStack m) := (g.localRegion (by decide) (by decide) (by decide)).1
  have hT : trRegion m ∈ frontWrites m := by simp [keccakWrites]
  have hS : scratchRegion m ∈ frontWrites m := by simp [keccakWrites]
  have hD : scaledRegion m ∈ frontWrites m := by simp [keccakWrites]
  refine CallGeometry.areas g (fun _ hr ↦ layer_parts g hr) ?_ ?_ ?_
  · have hh := List.Pairwise.of_cons ha.2.1
    change [trRegion m, scratchRegion m, scaledRegion m, ⟨keccakOutArg m, outBytes⟩].Pairwise
      (fun r q ↦ NativeRustcVm.Apart r.addr r.size q.addr q.size) at hh
    have hts := List.rel_of_pairwise_cons hh (show scratchRegion m ∈ [scratchRegion m, scaledRegion m,
      ⟨keccakOutArg m, outBytes⟩] from by simp)
    have htd := List.rel_of_pairwise_cons hh (show scaledRegion m ∈ [scratchRegion m, scaledRegion m,
      ⟨keccakOutArg m, outBytes⟩] from by simp)
    have hsd := List.rel_of_pairwise_cons (List.Pairwise.of_cons hh)
      (show scaledRegion m ∈ [scaledRegion m, ⟨keccakOutArg m, outBytes⟩] from by simp)
    unfold NativeRustcVm.Disjoint
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact within_apart (within_self _) hloc (Areas.apart_stack ha hT)
      · exact hts
      · exact htd
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact within_apart hloc (within_self _) (Apart.symm' (Areas.apart_stack ha hS))
      · exact within_apart hloc (within_self _) (Apart.symm' (Areas.apart_stack ha hD))
    · intro r hr
      rw [List.mem_singleton] at hr
      subst r
      exact hsd
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [layerWs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact write_under_outer g hT
      · exact (g.localRegion (j := 232) (k := claimBytes) (by decide) (by decide) (by decide)).2
      · exact write_under_outer g hS
      · exact write_under_outer g hD
    · exact within_apart g.stackWithin (within_self r) (Areas.stack_read ha (layer_read_mem hr))
  · intro w hw r hr
    have hread := layer_read_mem (m := m) (inst := inst) (values := values) hr
    simp only [layerWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact Areas.apart_read ha hT hread
    · exact within_apart hloc (within_self _) (Areas.stack_read ha hread)
    · exact Areas.apart_read ha hS hread
    · exact Areas.apart_read ha hD hread

theorem LayerGeometry.got (g : LayerGeometry m d a s inst values) :
    GotAt d verifyLayerStack ((layerWs m ++ layerRs a).map fun r ↦ (r.addr, r.size)) ["memcpy"] :=
  CallGeometry.got g _ (fun _ hr ↦ layer_parts g hr)

/-- The layer may write only scratch below the opening rows. -/
theorem LayerGeometry.layerWithin (g : LayerGeometry m d a s inst values) :
    Within (layerRegion (keccakScratch m)) (scratchRegion m) :=
  within_off (Areas.ok (outer_areas g.outer) (r := scratchRegion m) (by simp [keccakWrites])).2
    (by decide) (by decide)

omit [Labels] in
private theorem stay {r : Region} {rs : List Region} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (InAny rs))
    (hn : NativeRustcVm.NoWrap r.addr r.size) (hn' : ∀ w ∈ rs, NativeRustcVm.NoWrap w.addr w.size)
    (ha : ∀ w ∈ rs, NativeRustcVm.Apart r.addr r.size w.addr w.size) :
    Same d.dmem d'.dmem r.addr r.size := by
  refine Same.of_sameOutside hs ?_
  rintro i hi ⟨w, hw, hq⟩
  exact (ha w hw).not_inRange_add hn (hn' w hw) hi hq

abbrev LayerWrites (m d d' : MachineData) :=
  Writes d d' verifyLayerStack (layerChanges m)

private theorem write_regions_ok (g : LayerGeometry m d a s inst values) {r : Region}
    (hr : r ∈ ⟨stackBelow d verifyLayerStack, verifyLayerStack⟩ :: layerChanges m) :
    r.Ok d.dmem := by
  have hA := g.areas
  simp only [layerChanges, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact within_ok (show Within ⟨stackBelow d verifyLayerStack, verifyLayerStack⟩
      (stackRegion d verifyLayerStack) from ⟨le_rfl, by simp [stackRegion]⟩)
      ⟨g.stack.2.2, frame_noWrap g.stack le_rfl⟩
  · exact Areas.ok hA (by simp)
  · exact Areas.ok hA (by simp)
  · exact within_ok g.layerWithin (Areas.ok hA (by simp))
  · exact Areas.ok hA (by simp)

/-- Local fields after the callee's return address, apart from its running claim. -/
theorem LayerGeometry.sameFrame (g : LayerGeometry m d a s inst values) (hs : LayerWrites m d d')
    {j l : Nat} (hj : 56 ≤ j) (hl : j + l ≤ frameSize + 8) (hl' : 0 < l)
    (hmiss : j + l ≤ 232 ∨ 232 + claimBytes ≤ j) :
    Same d.dmem d'.dmem (off (frontBase m) j) l := by
  have hA := outer_areas g.outer
  have hF : NativeRustcVm.NoWrap (frontBase m) (frameSize + 8) :=
    frame_noWrap g.outer.1 front_frame_le
  have hloc := g.localRegion hj hl hl'
  refine stay (r := ⟨off (frontBase m) j, l⟩) hs (within_ok hloc.1
    (g.parentOk List.mem_cons_self)).2 (fun _ hw ↦ (write_regions_ok g hw).2) ?_
  intro w hw
  simp only [layerChanges, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact Apart.sub (Apart.symm' hloc.2) le_rfl (by simp)
  · exact within_apart hloc.1 (within_self _) (Apart.symm' (Areas.apart_stack hA (by simp [keccakWrites])))
  · have hjn : (off (frontBase m) j).toNat = (frontBase m).toNat + j :=
      toNat_off (by unfold NativeRustcVm.NoWrap at hF; omega)
    have hcn : (off (frontBase m) 232).toNat = (frontBase m).toNat + 232 :=
      toNat_off (by
        have : 232 < frameSize + 8 := by decide
        unfold NativeRustcVm.NoWrap at hF
        omega)
    change NativeRustcVm.Apart (off (frontBase m) j) l (off (frontBase m) 232) claimBytes
    unfold NativeRustcVm.Apart
    rw [hjn, hcn]
    omega
  · exact within_apart hloc.1 g.layerWithin
      (Apart.symm' (Areas.apart_stack hA (by simp [keccakWrites])))
  · exact within_apart hloc.1 (within_self _) (Apart.symm' (Areas.apart_stack hA (by simp [keccakWrites])))

/-- The first weights and the input-word equality coefficients lie outside the layer's work area. -/
theorem LayerGeometry.sameScratch (g : LayerGeometry m d a s inst values) (hs : LayerWrites m d d')
    {j l : Nat} (hj : j < scratchBytes) (hl : j + l ≤ scratchBytes)
    (hmiss : j + l ≤ weightsOff ∨ rowsOff ≤ j) :
    Same d.dmem d'.dmem (off (keccakScratch m) j) l := by
  have ha := g.areas
  have hS : scratchRegion m ∈ layerWs m := by simp
  have hA := Areas.ok ha (List.mem_append_left _ hS)
  have hsub := within_off hA.2 hj hl
  have hdis := List.Pairwise.of_cons ha.2.1
  have ht := List.rel_of_pairwise_cons hdis (show scratchRegion m ∈
    [runningRegion m, scratchRegion m, scaledRegion m] from by simp)
  have hc := List.rel_of_pairwise_cons (List.Pairwise.of_cons hdis) (show scratchRegion m ∈
    [scratchRegion m, scaledRegion m] from by simp)
  have hd := List.rel_of_pairwise_cons (List.Pairwise.of_cons (List.Pairwise.of_cons hdis))
    (show scaledRegion m ∈ [scaledRegion m] from by simp)
  refine stay (r := ⟨off (keccakScratch m) j, l⟩) hs (within_ok hsub hA).2
    (fun _ hw ↦ (write_regions_ok g hw).2) ?_
  intro w hw
  simp only [layerChanges, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact Apart.sub (within_apart hsub (within_self (stackRegion d verifyLayerStack))
      (Areas.apart_stack ha hS)) le_rfl (by simp [stackRegion])
  · exact within_apart hsub (within_self _) (Apart.symm' ht)
  · exact within_apart hsub (within_self _) (Apart.symm' hc)
  · have hn : (keccakScratch m).toNat + scratchBytes ≤ 2 ^ 64 := hA.2
    have h1 := toNat_off (b := keccakScratch m) (j := j) (by omega)
    have h2 := toNat_off (b := keccakScratch m) (j := weightsOff)
      (by
        have : weightsOff < scratchBytes := by decide
        omega)
    change NativeRustcVm.Apart (off (keccakScratch m) j) l
      (off (keccakScratch m) weightsOff) (rowsOff - weightsOff)
    unfold NativeRustcVm.Apart
    rw [h1, h2]
    have : weightsOff ≤ rowsOff := by decide
    omega
  · exact within_apart hsub (within_self _) hd

/-- Restore the caller's body invariant after `verify_layer`, whose stack ends below its claim. -/
theorem LayerGeometry.returnFrame (g : LayerGeometry m d a s inst values) (hs : LayerWrites m d d')
    (hsv : Saved d d') (hsp : rspOf d' = rspOf d + 8#64) : FrontBody m bodyOff d' := by
  have hS := g.outer.1
  have hA := outer_areas g.outer
  have htop : Same d.dmem d'.dmem (off (frontBase m) 2544) 56 :=
    g.sameFrame hs (by decide) (by decide) (by decide) (.inr (by decide))
  have hft (j : Nat) (hj : 2544 ≤ j) (hk : j < 2600) :
      d'.dmem.get? (off (frontBase m) j) = d.dmem.get? (off (frontBase m) j) := by
    have h := htop (j - 2544) (by omega)
    rw [show off (frontBase m) 2544 + BitVec.ofNat 64 (j - 2544) = off (frontBase m) j by
      rw [NativeRustcVm.Transcript.off_add, Nat.add_sub_cancel' hj]] at h
    exact h
  have hfr := g.frame.fr
  refine ⟨⟨by rw [hsp, hfr.sp]; exact NativeRustcVm.Transcript.off_add _ 48 8,
    ?_, ?_, kept_trans hfr.kept hsv.2,
    fun r hr hnot ↦ (hsv.1 r hr).trans (hfr.regs r hr hnot)⟩, ?_⟩
  · intro p hp
    have h1 := front_slots_le p hp
    have h2 : 2544 ≤ p.1 := by
      simp only [frontSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine NativeRustcVm.Transcript.bytesAt_congr (hfr.slot p hp) fun i hi ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rw [NativeRustcVm.Transcript.off_add]
    exact hft _ (by omega) (by change p.1 + 8 ≤ 2592 at h1; omega)
  · intro j hj
    change d'.dmem.get? (off (frontBase m) (2592 + j)) =
      m.dmem.get? (off (frontBase m) (2592 + j))
    exact (hft (2592 + j) (by omega) (by omega)).trans (hfr.ret j hj)
  · refine g.frame.same.trans' (hs.mono fun q ⟨r, hr, hq⟩ ↦ ?_)
    simp only [layerChanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact .inr (inRange_callee g.sp hS.2.1 hS.1 g.bound hq).1
    · exact .inl ⟨_, by simp [keccakWrites], hq⟩
    · exact .inr (inRange_frame_stack hS.2.1 hS.1 front_frame_le
        (off_in (o := 232) (n := claimBytes)
          ((frame_noWrap hS front_frame_le).mono (by decide)) (by decide) hq))
    · have hp : scratchRegion m ∈ frontWrites m := by simp [keccakWrites]
      exact .inl ⟨_, hp, within_range g.layerWithin (Areas.ok hA (List.mem_append_left _ hp)).2 hq⟩
    · exact .inl ⟨_, by simp [keccakWrites], hq⟩

/-- Every input used by the final opening survives a layer call. -/
theorem LayerGeometry.fixedAfter (g : LayerGeometry m d a s inst values) (hs : LayerWrites m d d')
    {first : KeccakClaimW} {committed : EW} {inputs : Array EW × EW}
    (h : LayerFixed m first committed inputs d.dmem) : LayerFixed m first committed inputs d'.dmem := by
  have hc := g.sameFrame hs (j := 1008) (l := claimBytes)
    (by decide) (by decide) (by decide) (.inr (by decide))
  have ci : ClaimAt d'.dmem (off (frontBase m) 1008) first := by
    refine ⟨NativeRustcVm.Layout.EWAt.of_same h.initialClaim.1 hc (by decide), ?_, ?_⟩
    · exact NativeRustcVm.Layout.BufEWAt.of_same h.initialClaim.2.1
        (hc.sub (o := 16) (k := 264) (by decide)) (by decide)
    · exact NativeRustcVm.Layout.BufEWAt.of_same h.initialClaim.2.2
        (hc.sub (o := 280) (k := 488) (by decide)) (by decide)
  have hw := g.sameScratch hs (j := 0) (l := weightsBytes)
    (by decide) (by decide) (.inl (by decide))
  change Same d.dmem d'.dmem (keccakScratch m + 0#64) weightsBytes at hw
  rw [BitVec.add_zero] at hw
  have wi : WeightsAt d'.dmem (keccakScratch m) first := ⟨h.initialWeights.1,
    NativeRustcVm.Layout.BytesAt.of_same h.initialWeights.2 hw (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.initialWeights.1]
      decide)⟩
  have hk := g.sameScratch hs (j := 143104) (l := 336) (by decide) (by decide) (.inr (by decide))
  have wk : NativeRustcVm.EWsAt d'.dmem (off (keccakScratch m) 143104) inputs.1.toList :=
    NativeRustcVm.Layout.BytesAt.of_same h.inputWeights hk (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.inputWeightsLen]
      decide)
  have keepWord {j : Nat} {w : UInt64} (hj : 56 ≤ j) (hle : j + 8 ≤ 232)
      (hw : NativeRustcVm.WordAt d.dmem (off (frontBase m) j) w) :
      NativeRustcVm.WordAt d'.dmem (off (frontBase m) j) w :=
    NativeRustcVm.Layout.WordAt.of_same hw
      (g.sameFrame hs hj (hle.trans (by decide)) (by decide) (.inl hle)) le_rfl
  exact ⟨ci, wi, wk, h.inputWeightsLen, keepWord (by decide) (by decide) h.log,
    keepWord (by decide) (by decide) h.instAddr, keepWord (by decide) (by decide) h.committedLo,
    keepWord (by decide) (by decide) h.committedHi, keepWord (by decide) (by decide) h.inputValueLo⟩

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
