module

public import NativeRustcVmX64.Whir.NextLevel.Basic

set_option linter.concreteInstances false

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Transcript LeanVM.Parameters
open NativeRustcVm (Region)

public section

variable [Labels] {a : Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m d d' : MachineData}

abbrev tailSame (m d : MachineData) :=
  SameOutside m.dmem d.dmem (fun p ↦ outputs m p ∨ InRange (stackBelow m nextLevelStack) nextLevelStack p)

/-- The suffix's frame allows the whole workspace, since authenticating rows uses its Merkle area. -/
theorem afterSqueezeBody {alphas ood : Array EW} {v lam : EW} {qs : Array UInt64} {t : TState}
    (h : AfterSqueeze a s level w alphas m ood v qs lam t d) : TailBody m d := by
  refine ⟨h.frame, fun p hp ↦ h.changes p ?_⟩
  rintro (⟨r, hr, hq⟩ | hq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp (.inl (.inl hq))
    · exact hp (.inl (.inr hq))
  · exact hp (.inr hq)

omit [Labels] in
theorem tailChanges (h : tailSame m d) :
    ChangesIn m d nextLevelStack [⟨workPtr m, whirBytes⟩, ⟨trPtr m, tstateBytes⟩] := by
  intro p hp
  apply h p
  rintro ((hw | ht) | hf)
  · exact hp (.inl ⟨_, List.mem_cons_self .., hw⟩)
  · exact hp (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ht⟩)
  · exact hp (.inr hf)

theorem PrefixInput.gotTail (c : PrefixInput a s level w m) (hs : tailSame m d)
    (l : Label) (hl : l ∈ ["memcpy", "memset"]) :
    ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  let areas := [(trPtr m, tstateBytes), (workPtr m, whirBytes)]
  have hg := c.got.areas (areas' := areas) (by intro ar hr; simp [areas] at hr; rcases hr with rfl | rfl <;> simp)
  apply GotAt.unchanged_vm hg c.stack _ _ l hl
  · intro ar hr
    simp only [areas, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact c.ts.footprint.1.2
    · exact c.workOut.2.1
  · intro p hp
    apply hs p
    rintro ((hw | ht) | hf)
    · exact hp (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hw⟩)
    · exact hp (.inr ⟨_, List.mem_cons_self .., ht⟩)
    · exact hp (.inl hf)

theorem PrefixInput.tailCtx (c : PrefixInput a s level w m) :
    TCtx m 256 nextLevelStack (trPtr m) a (outputs m) := by
  have t := c.context
  have hf := c.ts.footprint
  have ho := c.workOut
  refine ⟨t.stack, t.rc, t.tok, t.fp, t.hF, fun _ ↦ Or.inr, ?_, ?_, ?_, t.got, ?_⟩
  · rintro p (hw | hT) hR
    · exact not_inRange_of_apart ho.2.2.2.2.2 ho.2.1 t.rc.2.1 hw hR
    · exact t.orc _ (.inr hT) hR
  · rintro p (hw | hT) hA
    · exact not_inRange_of_apart ho.2.2.2.1 ho.2.1 hf.2.1.2 hw hA
    · exact t.oa _ (.inr hT) hA
  · rintro p (hw | hT) hf'
    · exact not_inRange_of_apart (Transcript.apart_frame ho.2.2.2.2.1 c.stack.1 t.hF)
        ho.2.1 t.fnw hw hf'
    · exact t.ofr _ (.inr hT) hf'
  · exact fun d hd ↦ c.gotTail hd "memcpy" (by simp)

theorem tailMatch (h : TailBody m d) {ret : BitVec 64} : Match (envNL m d [] ret) body d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨Frame.rsp_evalA h.fr, trivial⟩ trivial trivial trivial

/-- Every incoming argument is above the return word and disjoint from both outputs. -/
theorem PrefixInput.tailArg (c : PrefixInput a s level w m) {i : Nat} (hi : i < 3)
    (hs : tailSame m d) : NativeRustcVm.WordAt d.dmem (atF m (264 + 8 * i)) (UInt64.ofBitVec (stackArg m i)) := by
  have hn := c.args.2
  have ha := c.args_base
  have hN := c.stack.1
  have hnarg : NativeRustcVm.NoWrap (rspOf m + 8#64) 24 := by show _ ≤ _; rw [ha]; exact hn
  have e : atF m (264 + 8 * i) = off (rspOf m + 8#64) (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off (by have := c.frame_base; omega), c.frame_base, toNat_off (by omega), ha]
    have := c.tailCtx.hF
    omega
  rw [e]
  have hh : NativeRustcVm.Mapped m.dmem (off (rspOf m + 8#64) (8 * i)) 8 := by
    intro j hj
    rw [off_add]
    exact c.args.1 _ (by omega)
  have hword := NativeRustcVm.wordAt_of_mapped hh
  have hword' : NativeRustcVm.WordAt m.dmem (off (rspOf m + 8#64) (8 * i)) (UInt64.ofBitVec (stackArg m i)) := by
    have he : off (rspOf m + 8#64) (8 * i) = rspOf m + BitVec.ofNat 64 (8 + 8 * i) :=
      off_add (rspOf m) 8 (8 * i)
    rw [stackArg, ← he, UInt64.ofBitVec_toBitVec]
    exact hword
  refine hword'.of_sameOutside hs fun j hj hp ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [off_add] at hp
  have hin : InRange (rspOf m + 8#64) 24 (off (rspOf m + 8#64) (8 * i + j)) :=
    inRange_off_self (by omega) (by omega)
  rcases hp with (hw | ht) | hf
  · exact not_inRange_of_apart c.argW hnarg c.workOut.2.1 hin hw
  · exact not_inRange_of_apart c.argT hnarg c.ts.footprint.1.2 hin ht
  · rw [Sym.inRange_iff ((noWrap_stackBelow c.stack).mono (by omega)), stackBelow_toNat hN,
        toNat_off (by omega), ha] at hf
    omega

theorem PrefixInput.tailGot (c : PrefixInput a s level w m) (hs : tailSame m d)
    (hsp : rspOf d = prefixFrame m) {N : Nat} (hle : 256 + N ≤ nextLevelStack)
    {areas : List (BitVec 64 × Nat)}
    (hcover : ∀ ar ∈ areas, ∃ b ∈ (stackBelow m nextLevelStack, nextLevelStack + 8) ::
      ([(trPtr m, tstateBytes), (a.addr, a.size), (workPtr m, whirBytes),
        (rspOf m + 8#64, 24)] ++ rodataAreas),
      b.1.toNat ≤ ar.1.toNat ∧ ar.1.toNat + ar.2 ≤ b.1.toNat + b.2) :
    GotAt d N areas ["memcpy", "memset"] := by
  have hd : (stackBelow d N).toNat = (rspOf m).toNat - 256 - N := by
    rw [stackBelow_toNat (by rw [hsp, c.frame_base]; have := c.stack.1; omega), hsp, c.frame_base]
  apply GotAt.callee c.got (c.gotTail hs) _ _ hcover <;>
    rw [hd, stackBelow_toNat c.stack.1] <;> have := c.stack.1 <;> omega

theorem PrefixInput.workOff (c : PrefixInput a s level w m) {o : Nat} (ho : o < whirBytes) :
    (off (workPtr m) o).toNat = (workPtr m).toNat + o := by
  have h := c.workOut.2.1
  change (workPtr m).toNat + whirBytes ≤ 2 ^ 64 at h
  exact toNat_off (by omega)

theorem PrefixInput.frameOff (c : PrefixInput a s level w m) {o : Nat} (ho : o < 288) :
    (atF m o).toNat = (prefixFrame m).toNat + o := by
  have hn := (c.region (fun _ h ↦ h)).2
  change (prefixFrame m).toNat + 288 ≤ 2 ^ 64 at hn
  exact toNat_off (by omega)

theorem PrefixInput.workIn (c : PrefixInput a s level w m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = prefixFrame m) {N o n : Nat} (hle : 256 + N ≤ nextLevelStack) (hon : o + n ≤ whirBytes) :
    WhirIn d (off (workPtr m) o) n N := by
  have hw := c.workOut
  have h0 : WhirIn m (workPtr m) whirBytes nextLevelStack :=
    ⟨⟨hw.1, hw.2.1⟩, hw.2.2.2.2.1⟩
  have hin := WhirIn.sub (o := o) (n := n) h0 hon
  exact ⟨⟨Mapped.keeps hin.1.1 hk, hin.1.2⟩, Transcript.apart_callee hin.2 hsp c.stack.1 hle⟩

/-- The Merkle callee writes after the pending state and the query scratch. -/
theorem PrefixInput.pendingEnd (c : PrefixInput a s level w m) :
    gluedOff + 8 + gluedBytes * w.glued.size + gluedBytes ≤ merkleOff := by
  have hr := c.room
  change w.glued.size < 5 at hr
  change 760 + 2576 * w.glued.size + 2576 ≤ 15456
  omega

theorem PrefixInput.workOutAt (c : PrefixInput a s level w m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = prefixFrame m) {N o n : Nat} (hle : 256 + N ≤ nextLevelStack) (hon : o + n ≤ whirBytes) :
    OutOk d (trPtr m) a (off (workPtr m) o) n N := by
  have hi := c.workIn hk hsp hle hon
  have ho := c.workOut
  have sub {b : BitVec 64} {l : Nat} (h : Apart (workPtr m) whirBytes b l) :
      Apart (off (workPtr m) o) n b l := by
    have hn := ho.2.1
    change (workPtr m).toNat + whirBytes ≤ 2 ^ 64 at hn
    have hh := NativeRustcVm.toNat_add_ofNat_le (a := workPtr m) (i := o) (by omega)
    unfold Apart at h ⊢
    change (workPtr m + BitVec.ofNat 64 o).toNat + n ≤ b.toNat ∨
      b.toNat + l ≤ (workPtr m + BitVec.ofNat 64 o).toNat
    omega
  exact ⟨hi.1.1, hi.1.2, sub ho.2.2.1, sub ho.2.2.2.1, hi.2, sub ho.2.2.2.2.2⟩

theorem PrefixInput.gotLocal (c : PrefixInput a s level w m) {areas : List (BitVec 64 × Nat)}
    {o n : Nat} (ho : o + n ≤ 264) (h0 : o < 288) :
    ∃ b ∈ (stackBelow m nextLevelStack, nextLevelStack + 8) :: areas,
      b.1.toNat ≤ (atF m o).toNat ∧ (atF m o).toNat + n ≤ b.1.toNat + b.2 := by
  refine ⟨(stackBelow m nextLevelStack, nextLevelStack + 8), List.mem_cons_self .., ?_, ?_⟩
  · change (stackBelow m nextLevelStack).toNat ≤ (atF m o).toNat
    rw [stackBelow_toNat c.stack.1, c.frameOff h0, c.frame_base]
    have := c.stack.1
    have : 256 ≤ nextLevelStack := by native_decide
    omega
  · change (atF m o).toNat + n ≤ (stackBelow m nextLevelStack).toNat + (nextLevelStack + 8)
    rw [stackBelow_toNat c.stack.1, c.frameOff h0, c.frame_base]
    have := c.stack.1
    have : 256 ≤ nextLevelStack := by native_decide
    omega

theorem PrefixInput.gotWork (c : PrefixInput a s level w m) {areas : List (BitVec 64 × Nat)}
    (ha : (workPtr m, whirBytes) ∈ areas) {o n : Nat} (ho : o + n ≤ whirBytes) (h0 : o < whirBytes) :
    ∃ b ∈ areas, b.1.toNat ≤ (off (workPtr m) o).toNat ∧
      (off (workPtr m) o).toNat + n ≤ b.1.toNat + b.2 := by
  refine ⟨(workPtr m, whirBytes), ha, ?_, ?_⟩
  · change (workPtr m).toNat ≤ (off (workPtr m) o).toNat
    rw [c.workOff h0]; omega
  · change (off (workPtr m) o).toNat + n ≤ (workPtr m).toNat + whirBytes
    rw [c.workOff h0]; omega

theorem Staged.keep {ood : Array EW} {qs : Array UInt64} {v lam : EW}
    (h : Staged m w ood qs v lam d) (c : PrefixInput a s level w m)
    (hw : NativeRustcVm.Layout.Same d.dmem d'.dmem (workPtr m) merkleOff)
    (hv : NativeRustcVm.Layout.Same d.dmem d'.dmem (atF m 88) 24)
    (hl : NativeRustcVm.Layout.Same d.dmem d'.dmem (atF m 184) 24) : Staged m w ood qs v lam d' := by
  have hend := c.pendingEnd
  have hp := hw.sub (o := gluedOff + 8 + gluedBytes * w.glued.size) (k := gluedBytes) hend
  have hpos : NativeRustcVmX64.Whir.GlueLevel.pos w ≤ merkleOff := by
    change 760 + 2576 * w.glued.size ≤ 15456
    change 760 + 2576 * w.glued.size + 2576 ≤ 15456 at hend
    omega
  refine ⟨NativeRustcVmX64.Whir.GlueLevel.state_of_same_prefix h.work
    (by simpa only [off_zero] using hw.sub (o := 0) (by rwa [Nat.zero_add])) , ?_, ?_,
    NativeRustcVm.Layout.EWAt.of_same h.oodValue hv le_rfl, NativeRustcVm.Layout.EWAt.of_same h.challenge hl le_rfl⟩
  · exact NativeRustcVm.Layout.BufEWAt.of_same h.point (hp.sub (o := 32) (k := 728) (by native_decide)) (by native_decide)
  · obtain ⟨hn, hw, hs⟩ := h.queries
    have hq := hp.sub (o := 760) (k := queryBufBytes) (by native_decide)
    exact ⟨hn, NativeRustcVm.Layout.WordAt.of_same hw hq (by native_decide),
      NativeRustcVm.Layout.BytesAt.of_same hs (hq.sub (o := 8) (k := 8 * queryCap) (by native_decide)) (by
        rw [NativeRustcVm.length_wordsBytes]; omega)⟩

end
end NativeRustcVmX64.Whir.Levels.NL
