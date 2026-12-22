module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.CallGeometry

/-! Footprints of the opening call: locals and the disjoint pieces of the verifier's scratch. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.KeccakGkr
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (off toNat_off tstateBytes)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes weightsOff eqOff rowsOff rowsBytes scratchBytes outBytes)
open LeanVM.Protocol.Verifier NativeVm.Model

@[expose] public section

abbrev trArea (m : MachineData) := (⟨reg m .rdi, tstateBytes⟩ : Region)
abbrev scArea (m : MachineData) := (⟨keccakScratch m, scratchBytes⟩ : Region)
abbrev outArea (m : MachineData) := (⟨keccakOutArg m, outBytes⟩ : Region)
abbrev ptArea (m : MachineData) (inst : Array EW) := ewsRegion (reg m .rdx) inst.size
abbrev scratchPart (m : MachineData) (o n : Nat) := (⟨off (keccakScratch m) o, n⟩ : Region)
abbrev openEqArea (m : MachineData) := scratchPart m eqOff (24 * 2 ^ qkeccakSlotBits)
abbrev openRowsArea (m : MachineData) := scratchPart m rowsOff rowsBytes
abbrev combinedLocal (m : MachineData) (o n : Nat) := (⟨off (frontBase m) o, n⟩ : Region)
abbrev openIwArea (m : MachineData) := scratchPart m inputWeightsOff (24 * keccakInputWords)

abbrev combinedWs (m : MachineData) : List Region :=
  [trArea m, outArea m, openEqArea m, openRowsArea m]

abbrev combinedRs [Labels] (m : MachineData) (a : Region) (inst : Array EW) : List Region :=
  [a, ptArea m inst, combinedLocal m firstOff claimBytes, combinedLocal m runningOff claimBytes,
    combinedLocal m committedOff 24, combinedLocal m inputValueOff 24,
    ⟨keccakScratch m, weightsBytes⟩, scratchPart m weightsOff weightsBytes, openIwArea m,
    rcRegion, inputWindowsRegion, combinedLocal m 8 24]

end

public section

variable {m d : MachineData} {a : Region} {s : TState} {inst values : Array EW}

private theorem tr_mem : trArea m ∈ frontWrites m := by simp [keccakWrites]
private theorem sc_mem : scArea m ∈ frontWrites m := by simp [keccakWrites]
private theorem out_mem : outArea m ∈ frontWrites m := by simp [keccakWrites]

variable [Labels]

private theorem sc_nw (h : VerifyKeccakPre a s inst values m) : NativeRustcVm.NoWrap (keccakScratch m) scratchBytes :=
  (Areas.ok (outer_areas h) (List.mem_append_left _ sc_mem)).2

private theorem sc_within (h : VerifyKeccakPre a s inst values m) {o n : Nat}
    (ho : o < scratchBytes) (hn : o + n ≤ scratchBytes) : Within (scratchPart m o n) (scArea m) :=
  within_off (sc_nw h) ho hn

private theorem scratch_apart (h : VerifyKeccakPre a s inst values m) {o n o' n' : Nat}
    (ho : o < scratchBytes) (ho' : o' < scratchBytes) (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    NativeRustcVm.Apart (scratchPart m o n).addr n (scratchPart m o' n').addr n' := by
  have hn := sc_nw h
  have e : (off (keccakScratch m) o).toNat = (keccakScratch m).toNat + o :=
    toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)
  have e' : (off (keccakScratch m) o').toNat = (keccakScratch m).toNat + o' :=
    toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)
  change (off (keccakScratch m) o).toNat + n ≤ (off (keccakScratch m) o').toNat ∨
    (off (keccakScratch m) o').toNat + n' ≤ (off (keccakScratch m) o).toNat
  rw [e, e']
  omega

private theorem tr_out_sc (h : VerifyKeccakPre a s inst values m) :
    NativeRustcVm.Apart (trArea m).addr (trArea m).size (outArea m).addr (outArea m).size ∧
    NativeRustcVm.Apart (trArea m).addr (trArea m).size (scArea m).addr (scArea m).size ∧
    NativeRustcVm.Apart (outArea m).addr (outArea m).size (scArea m).addr (scArea m).size := by
  have hd := (outer_areas h).2.1
  change List.Pairwise (fun a b : Region ↦ NativeRustcVm.Apart a.addr a.size b.addr b.size)
    (outerStack m :: trArea m :: scArea m :: outArea m :: []) at hd
  have htail := hd.tail
  exact ⟨List.rel_of_pairwise_cons htail (by simp), List.rel_of_pairwise_cons htail (by simp),
    Apart.symm' (List.rel_of_pairwise_cons htail.tail (by simp))⟩

private theorem eq_within (h : VerifyKeccakPre a s inst values m) : Within (openEqArea m) (scArea m) :=
  sc_within h (by native_decide) (by native_decide)

private theorem rows_within (h : VerifyKeccakPre a s inst values m) : Within (openRowsArea m) (scArea m) :=
  sc_within h (by native_decide) (by native_decide)

private theorem loc_ws (h : VerifyKeccakPre a s inst values m) {r : Region} (hr : r ∈ combinedWs m) :
    ∃ p ∈ frontWrites m, Within r p := by
  simp only [combinedWs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, tr_mem, within_self _⟩
  · exact ⟨_, out_mem, within_self _⟩
  · exact ⟨_, sc_mem, eq_within h⟩
  · exact ⟨_, sc_mem, rows_within h⟩

theorem combined_write_cover (h : VerifyKeccakPre a s inst values m) :
    ∀ r ∈ combinedWs m, Within r (combinedLocal m 0 3616) ∨ ∃ p ∈ frontWrites m, Within r p :=
  fun _ hr ↦ .inr (loc_ws h hr)

private theorem combined_disjoint (h : VerifyKeccakPre a s inst values m) :
    NativeRustcVm.Disjoint (combinedWs m) := by
  obtain ⟨hto, hts, hos⟩ := tr_out_sc h
  exact .cons (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hto
    · exact within_apart (within_self _) (eq_within h) hts
    · exact within_apart (within_self _) (rows_within h) hts)
    (.cons (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact within_apart (within_self _) (eq_within h) hos
      · exact within_apart (within_self _) (rows_within h) hos)
      (.cons (by
        intro r hr
        rw [List.mem_singleton] at hr
        subst r
        exact scratch_apart h (by native_decide) (by native_decide) (by native_decide)) (.cons (by simp) .nil)))

private theorem opening_reads (g : CallGeometry (s := s) m d a inst values keccakOpenStack 0)
    {r : Region} (hr : r ∈ combinedRs m a inst) :
    (∃ p ∈ frontWrites m, Within r p) ∨
      (∃ p ∈ outerReads m a inst values, Within r p) ∨
        (Within r (outerStack m) ∧ NativeRustcVm.Apart (stackBelow d keccakOpenStack)
          (keccakOpenStack + 8) r.addr r.size) := by
  simp only [combinedRs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl ⟨_, by simp [outerReads], within_self _⟩)
  · exact .inr (.inl ⟨_, by simp [outerReads], within_self _⟩)
  · exact .inr (.inr (g.localRegion (by native_decide) (by native_decide) (by native_decide)))
  · exact .inr (.inr (g.localRegion (by native_decide) (by native_decide) (by native_decide)))
  · exact .inr (.inr (g.localRegion (by native_decide) (by native_decide) (by native_decide)))
  · exact .inr (.inr (g.localRegion (by native_decide) (by native_decide) (by native_decide)))
  · exact .inl ⟨_, sc_mem, ⟨le_rfl, Nat.add_le_add_left (show weightsBytes ≤ scratchBytes by native_decide) _⟩⟩
  · exact .inl ⟨_, sc_mem, sc_within g.outer (by native_decide) (by native_decide)⟩
  · exact .inl ⟨_, sc_mem, sc_within g.outer (by native_decide) (by native_decide)⟩
  · exact .inr (.inl ⟨_, by simp [outerReads, keccakTables], within_self _⟩)
  · exact .inr (.inl ⟨_, by simp [outerReads, keccakTables], within_self _⟩)
  · exact .inr (.inr (g.localRegion (by native_decide) (by native_decide) (by native_decide)))

private theorem opening_sep (h : VerifyKeccakPre a s inst values m)
    {w r : Region} (hw : w ∈ combinedWs m) (hr : r ∈ combinedRs m a inst) :
    NativeRustcVm.Apart w.addr w.size r.addr r.size := by
  obtain ⟨p, hp, hwp⟩ := loc_ws h hw
  have hA := outer_areas h
  have hs := h.1.1
  have hl (o n : Nat) (ho : o < frameSize + 8) (hn : o + n ≤ frameSize + 8) :
      Within (combinedLocal m o n) (outerStack m) := by
    have hF : frameSize ≤ verifyKeccakStack := by native_decide
    have H := NativeRustcVmX64.Layout.BuildFrame.off_fb_toNat h.1 hF ho
    change (stackBelow m verifyKeccakStack).toNat ≤ (off (frontBase m) o).toNat ∧
      (off (frontBase m) o).toNat + n ≤ (stackBelow m verifyKeccakStack).toNat + (verifyKeccakStack + 8)
    rw [H, stackBelow_toNat hs]
    exact ⟨by omega, by omega⟩
  have hro {r' : Region} (hr' : r' ∈ outerReads m a inst values) :
      NativeRustcVm.Apart w.addr w.size r'.addr r'.size :=
    within_apart hwp (within_self _) (Areas.apart_read hA hp hr')
  have hloc {o n : Nat} (ho : o < frameSize + 8) (hn : o + n ≤ frameSize + 8) :
      NativeRustcVm.Apart w.addr w.size (combinedLocal m o n).addr n :=
    within_apart hwp (hl o n ho hn) (Areas.apart_stack hA hp)
  have hex (o n : Nat) (ho : o < scratchBytes) (hn : o + n ≤ scratchBytes)
      (hEq : o + n ≤ eqOff ∨ eqOff + 24 * 2 ^ qkeccakSlotBits ≤ o)
      (hRow : o + n ≤ rowsOff ∨ rowsOff + rowsBytes ≤ o) :
      NativeRustcVm.Apart w.addr w.size (scratchPart m o n).addr n := by
    obtain ⟨_, hts, hos⟩ := tr_out_sc h
    simp only [combinedWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact within_apart (within_self _) (sc_within h ho hn) hts
    · exact within_apart (within_self _) (sc_within h ho hn) hos
    · exact scratch_apart h (by native_decide) ho (hEq.elim Or.inr Or.inl)
    · exact scratch_apart h (by native_decide) ho (hRow.elim Or.inr Or.inl)
  simp only [combinedRs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hro (by simp [outerReads])
  · exact hro (by simp [outerReads])
  · exact hloc (by native_decide) (by native_decide)
  · exact hloc (by native_decide) (by native_decide)
  · exact hloc (by native_decide) (by native_decide)
  · exact hloc (by native_decide) (by native_decide)
  · simpa only [scratchPart, NativeRustcVm.Transcript.off_zero] using hex 0 weightsBytes
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  · exact hex weightsOff weightsBytes (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  · exact hex inputWeightsOff (24 * keccakInputWords) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  · exact hro (by simp [outerReads, keccakTables])
  · exact hro (by simp [outerReads, keccakTables])
  · exact hloc (by native_decide) (by native_decide)

theorem combined_areas (g : CallGeometry (s := s) m d a inst values keccakOpenStack 0) :
    Areas d keccakOpenStack (combinedWs m) (combinedRs m a inst) ∧
    GotAt d keccakOpenStack ((combinedWs m ++ combinedRs m a inst).map fun r ↦ (r.addr, r.size))
      ["memcpy"] := by
  have hA := outer_areas g.outer
  have hpart : ∀ r ∈ combinedWs m ++ combinedRs m a inst,
      ∃ p ∈ outerStack m :: (frontWrites m ++ outerReads m a inst values), Within r p := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨p, hp, hpr⟩ := loc_ws g.outer hr
      exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hpr⟩
    · rcases opening_reads g hr with ⟨p, hp, hpr⟩ | ⟨p, hp, hpr⟩ | ⟨hpr, _⟩
      · exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hpr⟩
      · exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), hpr⟩
      · exact ⟨_, List.mem_cons_self, hpr⟩
  refine ⟨g.areas hpart (combined_disjoint g.outer) ?_ (fun _ hw _ hr ↦ opening_sep g.outer hw hr),
    ⟨fun l hl ↦ (g.got _ hpart).1 l (List.mem_cons.mpr (.inl (List.mem_singleton.mp hl))),
      by simp⟩⟩
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨p, hp, hpr⟩ := loc_ws g.outer hr
    exact within_apart g.stackWithin hpr (Apart.symm' (Areas.apart_stack hA hp))
  · rcases opening_reads g hr with ⟨p, hp, hpr⟩ | ⟨p, hp, hpr⟩ | ⟨_, hpr⟩
    · exact within_apart g.stackWithin hpr (Apart.symm' (Areas.apart_stack hA hp))
    · exact within_apart g.stackWithin hpr (Areas.stack_read hA hp)
    · exact hpr

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak
