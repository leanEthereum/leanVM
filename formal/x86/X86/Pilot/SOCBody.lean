module

public import X86.Pilot.SOCFresh
public import X86.Pilot.SOCKit2

/-!
# `stack_open::commit`: `Body` through a step that misses the prover state

A step (a walk, or a callee such as `hash_to_scalars`, `sample_vec`, `eq_sums`, `free` of a fresh block) whose writes
are in the stack outside frame words 32 to 40 and 96 to 160, in the registry, or at bytes that were not data memory,
and that keeps every registry entry at a data byte, keeps `Body` (`Body.keep`).
-/

namespace X86.Pilot.SOCBody

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg X86.Pilot.SOCFresh X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A byte data memory at the entry and outside the stream's block is data memory at every cut. -/
theorem kept_at {m : MachineData} {d : MachineData} (hcf : CallFrameOut m (B m) (ws m) (PsBlk m) d)
    {q : BitVec 64} (hm : (m.dmem.get? q).isSome) (hb : ¬PsBlk m q) : (d.dmem.get? q).isSome :=
  hcf.kept q hb hm

omit [XHostV] [AllocModel] in
/-- A byte of a mapped range. -/
theorem mapped_q {d : DataMem} {a q : BitVec 64} {n k : Nat} (h : Mapped d a n) (hq : InRange a k q) (hk : k ≤ n) :
    (d.get? q).isSome := by
  have hq' : (q - a).toNat < k := hq
  have := h _ (show (q - a).toNat < n by omega)
  rwa [add_sub_q] at this

omit [XHostV] [AllocModel] in
/-- The stream's block, its header the entry's, is the entry's block. -/
theorem blk_entry {m : MachineData} {d : DataMem} (h : ∀ q, InRange (strV m) 24 q → d.get? q = m.dmem.get? q)
    {q : BitVec 64} (hq : InRange (ptrAt d (strV m)) (blkAt d (strV m) 16) q) : PsBlk m q := by
  obtain ⟨hp, -⟩ := StackOpenPs.hdr_in (a := strV m) (o := 0) (by decide) h
  have hc := StackOpenPs.word_in (a := strV m) (o := 0) (by decide) h
  simp only [at', BitVec.add_zero] at hp hc
  have hc' : capAt d (strV m) = capAt m.dmem (strV m) := by unfold capAt; rw [hc]
  unfold blkAt at hq
  rw [hc', hp] at hq
  unfold PsBlk
  split at hq
  · unfold InRange at hq; omega
  · rwa [Nat.mul_comm] at hq

/-- The precondition's stack as a range. -/
theorem stk_ok {K : Nat} {m : MachineData} (hpre : Pre K m) : Mapped m.dmem (Stack K m).1 (Stack K m).2 ∧
    NoWrap (Stack K m).1 (Stack K m).2 ∧ Apart (Stack K m).1 (Stack K m).2 base size := by
  have h := hpre.stk
  unfold Stack
  rw [show stack + 232 + K = stack + (224 + K) + 8 by omega]
  exact ⟨h.wMap, h.wNw, h.wG⟩

omit [XHostV] [AllocModel] in
/-- No byte in two apart ranges. -/
theorem not_both {a b q : BitVec 64} {n k : Nat} (ha : Apart a n b k) (hna : NoWrap a n) (hnb : NoWrap b k)
    (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  unfold NoWrap at hna hnb
  rw [inRange_iff hna] at h1
  rw [inRange_iff hnb] at h2
  unfold Apart at ha
  omega

/-- The stream's block at the entry, nonempty: apart as the precondition says. -/
theorem sblk {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (hb : PsBlk m q) :
    capAt m.dmem (strV m) ≠ 0 ∧ (sBlk m).1 = ptrAt m.dmem (strV m) ∧ (sBlk m).2 = 16 * capAt m.dmem (strV m) ∧
      NoWrap (ptrAt m.dmem (strV m)) (16 * capAt m.dmem (strV m)) := by
  have hc : capAt m.dmem (strV m) ≠ 0 := fun h0 => by
    unfold PsBlk InRange at hb; rw [h0] at hb; omega
  have hv := (hpre.psOk.stream.own hc).2.2.2.1
  rw [Nat.mul_comm] at hv
  refine ⟨hc, rfl, ?_, hv⟩
  show blkAt m.dmem (strV m) 16 = _
  unfold blkAt
  simp only [hc, ite_false]
  omega

/-- A byte of the stream's block at the entry is data memory there. -/
theorem blk_data {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (hb : PsBlk m q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨hc, -, -, -⟩ := sblk hpre hb
  obtain ⟨-, -, o3, -, -, -⟩ := hpre.psOk.stream.own hc
  exact mapped_q o3 hb (by show 16 * capAt m.dmem (strV m) ≤ capAt m.dmem (strV m) * 16; omega)

/-- A stack byte is outside the stream's block. -/
theorem stk_notB {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64}
    (hq : InRange (Stack K m).1 (Stack K m).2 q) : ¬PsBlk m q := fun hb => by
  obtain ⟨hc, e1, e2, hv⟩ := sblk hpre hb
  have ha := hpre.sbK hc
  rw [e1, e2] at ha
  exact not_both ha hv (stk_ok hpre).2.1 hb hq

/-- A stack byte is data memory at every cut. -/
theorem stk_data {K : Nat} {m : MachineData} (hpre : Pre K m) {d : MachineData}
    (hcf : CallFrameOut m (B m) (ws m) (PsBlk m) d) {q : BitVec 64} (hq : InRange (Stack K m).1 (Stack K m).2 q) :
    (d.dmem.get? q).isSome := by
  have hm := (stk_ok hpre).1
  have := add_sub_q (Stack K m).1 q
  have hq' : (q - (Stack K m).1).toNat < (Stack K m).2 := hq
  refine kept_at hcf ?_ (stk_notB hpre hq)
  rw [← this]
  exact hm _ hq'

/-- A byte of `ps`'s 280 is data memory at every cut. -/
theorem ps_data {K : Nat} {m : MachineData} (hpre : Pre K m) {d : MachineData}
    (hcf : CallFrameOut m (B m) (ws m) (PsBlk m) d) {q : BitVec 64} (hq : InRange (psA m) 280 q) :
    (d.dmem.get? q).isSome := by
  obtain ⟨hs, -, -, -⟩ := hpre.psR q (.inl hq)
  refine kept_at hcf hs fun hb => ?_
  obtain ⟨hc, e1, e2, hv⟩ := sblk hpre hb
  have ha := hpre.sbS hc
  rw [e1, e2] at ha
  exact not_both ha hv hpre.psN hb hq

/-- A frame byte as a stack byte. -/
theorem frame_stk {K : Nat} {m : MachineData} (hpre : Pre K m) {o n : Nat} (ho : o + n ≤ 232) (hn : 0 < n)
    {q : BitVec 64}
    (hq : InRange (at' (B m) o) n q) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine stack_in hpre (by rw [toNat_add_ofNat _ _ (by omega), hB]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega), hB]; omega) hq

/-- The stack is apart from the registry. -/
theorem stk_notG {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64}
    (hq : InRange (Stack K m).1 (Stack K m).2 q) : ¬InRange base size q := fun hb =>
  not_both (stk_ok hpre).2.2 (stk_ok hpre).2.1 base_nw hq hb

/-- **`Body` through a step that misses the prover state.** -/
theorem Body.keep {K : Nat} {m : MachineData} (hpre : Pre K m) {st st' : MachineState} (bd : Body K m st)
    (hcf : CallFrameOut m (B m) (ws m) (PsBlk m) st'.data) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → (InRange (Stack K m).1 (stack + 224 + K) q ∧ ¬InRange (at' (B m) 32) 8 q ∧
      ¬InRange (at' (B m) 96) 64 q) ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hk : Kept st.data.dmem st'.data.dmem)
    (h12 : reg st'.data .r12 = reg st.data .r12) (h14 : reg st'.data .r14 = reg st.data .r14)
    (h15 : reg st'.data .r15 = reg st.data .r15) (hbx : reg st'.data .rbx = reg st.data .rbx) : Body K m st' := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have sw : ∀ {q}, InRange (Stack K m).1 (stack + 224 + K) q → InRange (Stack K m).1 (Stack K m).2 q := fun h => by
    unfold InRange at h ⊢; rw [hS2]; omega
  -- a byte `X` holds at is not data memory at `st` unless it is in the stack or the registry
  have hnd : ∀ q, X q → (st.data.dmem.get? q).isSome → InRange (Stack K m).1 (Stack K m).2 q ∨
      InRange base size q := fun q hx hs => by
    rcases hX q hx with h | h | h
    · exact .inl (sw h.1)
    · exact .inr h
    · rw [h] at hs; exact absurd hs (by decide)
  have fr : SameOutside m.dmem st'.data.dmem (Wr K m) := (bd.fr.trans hf).mono fun q h => by
    rcases h with h | h
    · exact h
    · rcases hX q h with h | h | h
      · exact .inr (.inr (.inl h.1))
      · exact .inr (.inr (.inr (.inl h)))
      · cases e : m.dmem.get? q with
        | none => exact .inr (.inr (.inr (.inr (.inl e))))
        | some v =>
          by_cases hb : PsBlk m q
          · exact .inr (.inr (.inr (.inr (.inr hb))))
          · have := kept_at bd.cf (by rw [e]; rfl) hb
            rw [h] at this
            exact absurd this (by decide)
  have h280 : ∀ q, InRange (psA m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hf q fun hx => by
    rcases hnd q hx (ps_data hpre bd.cf hq) with h | h
    · exact not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq h
    · exact not_both hpre.psG hpre.psN base_nw hq h
  have hdr := hdr_in (a := strV m) (o := 0) (by decide) fun q hq => h280 q (strV_in hq)
  have hc := word_in (a := strV m) (o := 0) (by decide) fun q hq => h280 q (strV_in hq)
  simp only [at', BitVec.add_zero] at hdr hc
  have hcap : capAt st'.data.dmem (strV m) = capAt st.data.dmem (strV m) := by unfold capAt; rw [hc]
  have hpos : 0 < (argsOf m).cwLen := by
    show 0 < stN m * 2 ^ rtOf m
    have := hpre.lanes; have := hpre.nl1
    exact Nat.mul_pos (by rw [hpre.lanes]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have pdk := PDAt.keep bd.pd hpos hf (fun q hx hq => by
      rcases hnd q hx (stk_data hpre bd.cf (frame_stk hpre (by decide) (by decide) hq)) with h | h
      · rcases hX q hx with h' | h' | h'
        · exact h'.2.2 hq
        · exact stk_notG hpre h h'
        · exact absurd (stk_data hpre bd.cf (frame_stk hpre (by decide) (by decide) hq)) (by rw [h']; decide)
      · exact stk_notG hpre (frame_stk hpre (by decide) (by decide) hq) h)
    (fun q hx hq => by
      obtain ⟨hn, hs, hg⟩ := pdb_byte bd.pd hq
      rcases hnd q hx hs with h | h
      · have hm := (stk_ok hpre).1
        have e := add_sub_q (Stack K m).1 q
        have hq' : (q - (Stack K m).1).toNat < (Stack K m).2 := h
        have := hm _ hq'
        rw [e, hn] at this
        exact absurd this (by decide)
      · exact hg h)
    (fun q hq => hlv q (pdb_byte bd.pd hq).2.1) (fun q _ => hk q)
  refine ⟨hcf, fr, fun q hq hb => (hlv q (kept_at bd.cf hq hb)).trans (bd.lv q hq hb), img_keep hpre fr,
    h12.trans bd.r12, h14.trans bd.r14, h15.trans bd.r15, hbx.trans bd.rbx, ?_, pdk.1,
    psOk_at bd.psOk h280 hk hlv, fun q hq => bd.sOld q (by unfold blkAt at hq ⊢; rwa [hdr.1, hcap] at hq),
    fun q hq => ?_, by rw [hdr.2]; exact bd.len, fun q hq hb => bd.sPD q
      (by unfold blkAt at hq ⊢; rwa [hdr.1, hcap] at hq) ((pdk.2 q).mp hb)⟩
  · refine (hf.word fun j hj hx => ?_).trans bd.w32
    have hq : InRange (at' (B m) 32) 8 (at' (B m) 32 + BitVec.ofNat 64 j) := inR hj
    rcases hnd _ hx (stk_data hpre bd.cf (frame_stk hpre (by decide) (by decide) hq)) with h | h
    · rcases hX _ hx with h' | h' | h'
      · exact h'.2.1 hq
      · exact stk_notG hpre h h'
      · exact absurd (stk_data hpre bd.cf (frame_stk hpre (by decide) (by decide) hq)) (by rw [h']; decide)
    · exact stk_notG hpre (frame_stk hpre (by decide) (by decide) hq) h
  · refine (hf q fun hx => ?_).trans (bd.mkE q hq)
    obtain ⟨hs, hnS, hnG, -⟩ := hpre.psR q (mk_sub hq)
    rcases hnd q hx (by rw [bd.mkE q hq]; exact hs) with h | h
    · exact hnS h
    · exact hnG h

end

end

end X86.Pilot.SOCBody
