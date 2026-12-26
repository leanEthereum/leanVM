module

public import ProverAsm.Commit.X64.Ood.Entry.After
public import ProverAsm.Commit.X64.Ood.Entry.Commit
public import ProverAsm.Commit.X64.Finish.Nodes

/-!
# `add_root`'s call between the commitment and `ood_sample`

`root_pre`: `add_root`'s precondition at its entry `m2`, from `CommitPost` at 3673 and `OodEntry` at 3267: the
runtime as the commitment left it, the `ProverState` as at 3267 (`Left.get_slot`, `Left.get_block`), the root in the
frame at `2688`. `root_writes_off`, `root_inTask`: `IN_TASK`'s two words are off all that the call writes.
`root_after`: from `add_root`'s postcondition at 3677, `After`: the commitment and `add_root` are one call that
dispatches and frees the proof's old block.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr AddRootPre AddRootPost addRootStack rootObserved)
open ProverAsm.Transcript.X64Tier (inRange_add)
open ProverAsm.Commit.X64 (Apart.symm)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sx : Nat} {σ0 σ1 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m1 m2 m3 : MachineData} {lines : Nat → BitVec 64 × Nat} {root : Digest256}

/-- **`add_root`'s entry state `m2`** after `commit_keeping`'s stop `m1`: the walk wrote the callees' return slot. -/
structure AtCall (m0 m1 m2 : MachineData) : Prop where
  rsp : rspOf m2 = Fragment.fragBase m0
  rdi : reg m2 .rdi = frameAt m0 960
  rsi : reg m2 .rsi = frameAt m0 2688
  df : m2.df = false
  kept : Kept m1.dmem m2.dmem
  same : SameOutside m1.dmem m2.dmem (InRange (Fragment.fragBase m0) 8)

/-- The callees' return slot is on the start's stack. -/
theorem retSlot_scr (hstk : StackOk m0 S) (h8 : 8 ≤ (rspOf m0).toNat) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : InRange (Fragment.fragBase m0) 8 q) : scratchRet m0 S q := by
  have hsub := Fragment.sub_toNat hstk.1
  have hfb := Fragment.fragBase_toNat h8
  have hl := (rspOf m0).isLt
  have := hstk.1
  have := hstk.2.1
  unfold scratchRet
  rw [inRange_iff (by rw [hfb]; omega), hfb] at hq
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- The callees' return slot is no byte of the frame above the return address. -/
theorem retSlot_frame (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {o n : Nat}
    (hon : o + n ≤ 2888) {q : BitVec 64} (hq : InRange (frameAt m0 o) n q) :
    ¬ InRange (Fragment.fragBase m0) 8 q := fun h => by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  have h8 := e.frame.1
  have hfb := Fragment.fragBase_toNat h8
  have hfa : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hfb]; omega), hfb] at h
  rw [inRange_iff (by rw [hfa]; omega), hfa] at hq
  omega

/-- **What the pool reads at 3673 is off `add_root`'s way**: none of the runtime's then, off the callees' stack, the
frame and the proof's block. -/
theorem reads_off_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off m1.dmem q) :
    ¬ σ1.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRegions (pv.block 1) q := by
  have hsh : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q →
      ¬ σ1.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRegions (pv.block 1) q := fun hs => by
    obtain ⟨h1, -, -, hin⟩ := e.frame.sharedApart.2.2.2.1 q hs
    exact ⟨(c.byte fun hr => (held_shared h e hs).1 (.inl hr)).2.1, h1,
      fun hf => hin ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩, fun ⟨b, hb, hb1⟩ =>
      hin ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hb1⟩⟩
  rcases poolReads_back c.rt hq with (hq | ⟨i, hi, hc⟩) | hq
  · exact hsh (.inl hq)
  · have hsc : InRegions (sc.regions T) q :=
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
    exact ⟨((c.rt.2.2.1.1.2.2.2.1 i hi).2.2.2.1 q hc).1, fun hs => e.frame.stackScratch hs hsc,
      fun hf => (e.frame.byte hf).2 hsc, fun ⟨b, hb, hb1⟩ => e.scratch q hsc ⟨b, List.mem_append_left _ hb, hb1⟩⟩
  · exact hsh (shared_of_pool (.inr hq))

/-- **The runtime at `add_root`'s entry** is the commitment's. -/
theorem call_rt (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (a : AtCall m0 m1 m2) :
    DispatchRt rt σ0 σ1 pool wp cell T sc [] lines m0 m2 := by
  have hRt := h.2.2.2.1
  have hfrag : ∀ q, InRange (Fragment.fragBase m0) 8 q → Fragment.InFrag m0 2888 q := fun q hq =>
    ProverAsm.Transcript.X64Tier.InRange.mono hq (by decide)
  refine c.rt.keep a.kept a.same (fun q hq => ⟨?_, fun hr => (reads_off_call h e c hr).2.2.1 (hfrag q hq)⟩)
    fun l hl i hi hq => hRt.2.2.2.2.2 l hl i hi (retSlot_scr hRt.1 e.frame.1 hS hq)
  exact (c.byte fun hr => (held_frag hRt hS e (hfrag q hq)).1 (.inl hr)).2.1

/-- **`add_root`'s precondition at its entry.** -/
theorem root_pre (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSx : addRootStack Sx + 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (a : AtCall m0 m1 m2)
    (hroot : DigestsAt m1.dmem (frameAt m0 2688) [root]) :
    AddRootPre rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ root m2 := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  have hstk := hRt.1
  have hal : (rspOf m0).toNat % 16 = 0 := h.2.1
  have h8 := e.frame.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  have hfb := Fragment.fragBase_toNat h8
  have hsub := Fragment.sub_toNat hstk.1
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hD := call_rt h hS e c a
  have hsub2 : (rspOf m2 - BitVec.ofNat 64 (addRootStack Sx)).toNat = (rspOf m0).toNat - 8 - addRootStack Sx := by
    rw [a.rsp, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
  have hscr : ∀ q, scratchRet m2 (addRootStack Sx) q → scratchRet m0 S q := fun q hq =>
    Fragment.callee_scratchRet hstk hSx a.rsp hq
  have hheld : ∀ q, Held σ0 T sc pv m0 q → (m2.dmem.get? q).isSome ∧ ¬ σ1.own q := fun q hq => by
    obtain ⟨h1, h2, -⟩ := c.byte fun hr => hq.1 (.inl hr)
    exact ⟨a.kept q h1, h2⟩
  -- the regions of the call
  have hrc : rcR ∈ heldR sc m0 msg := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
  have hrcE := e.regs.entry (held_mem hrc)
  have hblk : ∀ b ∈ pv.block 1, OffStack m0 S b.1 b.2 := fun b hb =>
    (e.regs.entry (List.mem_append_left _ (OodEntry.block_mem hb))).1
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hslot : ∀ o n, 0 < n → o + n ≤ 2888 → OffStack m2 (addRootStack Sx) (frameAt m0 o) n := fun o n hn hon =>
    e.frame.offStack hstk hSx a.rsp hn hon
  have hframeB : ∀ b ∈ pv.block 1, Apart (frameAt m0 8) 2880 b.1 b.2 := fun b hb =>
    (List.pairwise_cons.mp e.regs.pw).1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hslotB : ∀ o n, 8 ≤ o → 0 < n → o + n ≤ 2888 → ∀ b ∈ pv.block 1, Apart (frameAt m0 o) n b.1 b.2 :=
    fun o n ho hn hon b hb => by
      have := hframeB b hb
      unfold Apart at this ⊢
      rw [hfa 8 (by omega)] at this
      rw [hfa o (by omega)]
      omega
  have hblocks : (⟨pv, ⟨0, p⟩, []⟩ : ProverAsm.Statement.TranscriptTier.PsHeap).blocks = pv.block 1 := by
    simp [ProverAsm.Statement.TranscriptTier.PsHeap.blocks, VecHdr.block]
  have hnwS : NoWrap (rspOf m2 - BitVec.ofNat 64 (addRootStack Sx)) (addRootStack Sx + 8) := by
    unfold NoWrap
    rw [hsub2]
    omega
  -- the `ProverState` is as at 3267
  have hps : ProverAsm.Statement.TranscriptTier.ProverStateAt σ1 m2.dmem (frameAt m0 960) sponge proof []
      ⟨pv, ⟨0, p⟩, []⟩ := by
    refine ProverAsm.Transcript.X64Tier.ProverStateAt.keep_rt e.ps
      (R := fun q => ¬ (InRange (frameAt m0 960) 288 q ∨ InRegions (pv.block 1) q)) (fun q hq => ?_)
      (fun q hq => ?_) fun b hb => ?_
    · rcases not_not.mp hq with hq | hq
      · exact (a.same q (retSlot_frame e (by decide) hq)).trans (c.get_slot hRt hS e (by decide)
          (fun s hs => (commitSlots_ok s hs).2.1) hq)
      · refine (a.same q fun hr => ?_).trans (c.get_block hRt e hq)
        exact (block_off hRt e hq).2.2.1 (retSlot_scr hstk h8 hS hr)
    · rw [hblocks]
      exact ⟨fun h1 => hq (.inl h1), fun h1 => hq (.inr h1)⟩
    · rw [hblocks] at hb
      obtain ⟨hlive, -, hnw⟩ := e.block hb
      refine c.rt.2.1 b hlive (fun hs => ?_) List.not_mem_nil
      have hpos : 0 < b.2 := (hRt.2.2.1.2.2 b hlive).2.2.2.2.1
      have hq : InRange b.1 b.2 b.1 := inRange_self hpos
      exact e.scratch _ (blocks_regions ⟨b, hs, hq⟩) ⟨b, List.mem_append_left _ hb, hq⟩
  dsimp only [AddRootPre, ProverAsm.Statement.TranscriptTier.PsCallPre]
  rw [a.rdi, a.rsi, hblocks]
  refine ⟨⟨a.df, by rw [a.rsp, hfb]; omega, ⟨⟨by rw [a.rsp, hfb]; omega, by rw [a.rsp, hfb]; omega,
      fun i hi => (hheld _ (held_scr hRt e (hscr _ (inRange_add _ hi)))).1⟩, hD.1.1, hD.1.2.1,
      fun q hq => (hheld q (held_scr hRt e (hscr q hq))).2, hD.1.2.2,
      fun l hl i hi hq => hRt.2.2.2.2.2 l hl i hi (hscr _ hq)⟩, hps, ⟨fun r hr => ?_, ?_⟩, ?_, ?_⟩, ?_, e.ground, ?_⟩
  · -- no region wraps
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | hr
    · exact hnwS
    · exact hrcE.1.1
    · exact (hslot 2688 32 (by decide) (by decide)).1
    · exact (hslot 960 288 (by decide) (by decide)).1
    · exact (hblk r hr).1
  · -- pairwise apart
    simp only [List.cons_append, List.nil_append]
    have hrcp := hrcE.1.callee hstk hSx a.rsp
    refine .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => ?_) ?_)))
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact Apart.symm hrcp.2
      · exact Apart.symm (hslot 2688 32 (by decide) (by decide)).2
      · exact Apart.symm (hslot 960 288 (by decide) (by decide)).2
      · exact Apart.symm ((hblk r hr).callee hstk hSx a.rsp).2
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · exact Apart.symm (slot_held e (o := 2688) (n := 32) (by decide) (by decide) (by decide) hrc)
      · exact Apart.symm (slot_held e (o := 960) (n := 288) (by decide) (by decide) (by decide) hrc)
      · exact block_apart e hrc hr
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · show Apart (frameAt m0 2688) 32 (frameAt m0 960) 288
        unfold Apart
        rw [hfa 2688 (by decide), hfa 960 (by decide)]
        omega
      · exact hslotB 2688 32 (by decide) (by decide) (by decide) r hr
    · exact hslotB 960 288 (by decide) (by decide) (by decide) r hr
    · unfold VecHdr.block
      split
      · exact .nil
      · exact List.pairwise_singleton _ _
  · -- none of the runtime's
    rintro q ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hheld q (held_frag hRt hS e (e.frame.inFrag_slot (o := 960) (n := 288) (by decide) hin))).2
    · exact (hheld q (held_reg h e hrc hin)).2
    · exact (hheld q (held_frag hRt hS e (e.frame.inFrag_slot (o := 2688) (n := 32) (by decide) hin))).2
  · exact Fragment.GotApart.sub e.frame.gotApart fun q hq =>
      e.frame.inFrag_slot (o := 960) (n := 288) (by decide) hq
  · -- the round constants
    intro i hi
    have hq : InRange rcR.1 rcR.2 (rcR.1 + BitVec.ofNat 64 i) := inRange_add _ hi
    refine ((a.same _ fun hr => ?_).trans (c.get_reg hS h e hrc hq)).trans (h.2.2.2.2.2.2.2.2.2.1 i hi)
    exact (reg_off hstk hS e hrc hq).1 (retSlot_scr hstk h8 hS hr)
  · -- the root
    intro i hi
    have hb : BytesAt m1.dmem (frameAt m0 2688) (digestBytes root) := by
      have := hroot.2
      rwa [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
    have hi' : i < 32 := by rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at hi; exact hi
    exact (a.same _ (retSlot_frame e (o := 2688) (n := 32) (by decide) (inRange_add _ hi'))).trans (hb i hi)

/-- **A held region is off each part of what the call may write**, from 3673 to 3677: the callees' return slot, which the
walk writes, then `AddRootPost`'s write set in its order: the runtime's memory, `add_root`'s stack, the `ProverState`,
the proof's block, what is not data memory at the call. -/
theorem root_writes_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hSx : addRootStack Sx + 8 ≤ S) (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (a : AtCall m0 m1 m2) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InRange (Fragment.fragBase m0) 8 q ∧ ¬ σ1.own q ∧ ¬ scratch m2 (addRootStack Sx) q ∧
      ¬ InRange (frameAt m0 960) 288 q ∧ ¬ InRegions (pv.block 1) q ∧ ¬ (m2.dmem.get? q).isNone := by
  have hS : 8 ≤ S := by omega
  have hstk := h.2.2.2.1.1
  have hH := held_reg h e hr hq
  obtain ⟨hs, -, hf⟩ := reg_off hstk hS e hr hq
  obtain ⟨h1, h2, -⟩ := c.byte fun hx => hH.1 (.inl hx)
  exact ⟨fun hx => hs (retSlot_scr hstk e.frame.1 hS hx), h2,
    fun hx => hs (Fragment.callee_scratchRet hstk hSx a.rsp
      (ProverAsm.Transcript.X64Tier.InRange.mono hx (Nat.le_add_right _ _))),
    fun hx => hf (e.frame.inFrag_slot (o := 960) (n := 288) (by decide) hx), fun hx => hH.1 (.inr hx),
    not_none_of_some (a.kept q h1)⟩

/-- **`IN_TASK`'s two words at 3677**, kept by the walk and `add_root` from 3673. -/
theorem root_inTask (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSx : addRootStack Sx + 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (a : AtCall m0 m1 m2)
    (hq : AddRootPost rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ root m2 m3)
    (hw : WordAt m1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
      WordAt m1.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0) :
    WordAt m3.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
      WordAt m3.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
  dsimp only [AddRootPost, ProverAsm.Statement.TranscriptTier.ProofGrown] at hq
  rw [a.rdi] at hq
  obtain ⟨σ2, pv', hpost, -⟩ := hq
  refine inTask_keep (m0 := m0) (msg := msg) (fun r hr q hin => ?_) hw
  obtain ⟨hret, hown, hstk, hps, hblk, hunm⟩ := root_writes_off h hSx e c a hr hin
  refine (hpost.2.2.2.1 q ?_).trans (a.same q hret)
  rintro (hx | hx | (hx | hx | hx) | hx)
  · exact hown hx
  · exact hstk hx
  · exact hps hx
  · exact hblk hx
  · exact hx
  · exact hunm hx

/-- **What `add_root` leaves at 3677**: `After` from 3267, the `ProverState` with the root observed and appended to the
proof, the direction flag clear, the callee-saved registers, and the frame's bytes but the `ProverState`'s. -/
theorem root_after (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSx : addRootStack Sx + 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (a : AtCall m0 m1 m2) (hrsp : rspOf m3 = rspOf m2 + 8#64)
    (hq : AddRootPost rt Sx σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ root m2 m3) :
    ∃ σ2 pv', After rt S σ0 T pool wp cell sc pv m0 σ2 lines (pv'.ptr, pv'.cap.toNat) m3 ∧
      ProverAsm.Statement.TranscriptTier.ProverStateAt σ2 m3.dmem (frameAt m0 960) (rootObserved sponge root)
        (proof ++ digestBytes root) [] ⟨pv', ⟨0, p⟩, []⟩ ∧ m3.df = false ∧
      (∀ r, calleeSaved r = true → m3.regs.get64 r = m2.regs.get64 r) ∧
      ∀ o n, o + n ≤ 2888 → (o + n ≤ 960 ∨ 1248 ≤ o) → ∀ q, InRange (frameAt m0 o) n q →
        m3.dmem.get? q = m1.dmem.get? q := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  have hstk := hRt.1
  have h8 := e.frame.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  have hfa : ∀ o, o < 2888 → (frameAt m0 o).toNat = (rspOf m0).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega)
  have hD := call_rt h hS e c a
  dsimp only [AddRootPost, ProverAsm.Statement.TranscriptTier.ProofGrown] at hq
  rw [a.rdi] at hq
  obtain ⟨σ2, pv', hpost, hps, hswap, hmoved, hno, -, hdf⟩ := hq
  have hcapL : 0 < pv'.cap.toNat := by
    have : (proof ++ digestBytes root).length ≤ pv'.cap.toNat := hps.2.1.1.2.2.2
    rw [List.length_append, ProverAsm.Commit.X64.Finish.length_digestBytes] at this
    omega
  have hnewB : pv'.block 1 = [(pv'.ptr, pv'.cap.toNat)] := by
    rw [ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt hcapL, Nat.one_mul]
  have hpsF : ∀ q, InRange (frameAt m0 960) 288 q → Fragment.InFrag m0 2888 q := fun q hq =>
    e.frame.inFrag_slot (o := 960) (n := 288) (by decide) hq
  -- a byte outside the start's changeable memory is mapped at the call and none of the runtime's
  have clean : ∀ q, ¬ RtMem σ0 T sc.lines m0.dmem q → (m2.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := c.byte hq
    exact ⟨a.kept q h1, h2, h3⟩
  have bclean : ∀ q, InRegions (pv.block 1) q → (m2.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun q hq =>
    clean q (block_off hRt e hq).1
  -- the new block's bytes
  have hnew : ∀ q, InRange pv'.ptr pv'.cap.toNat q →
      σ1.own q ∨ (m2.dmem.get? q).isNone ∨ InRegions (pv.block 1) q := fun q hq => by
    rcases hmoved with hm | hm
    · exact .inr (.inr ⟨(pv'.ptr, pv'.cap.toNat), by rw [← hm, hnewB]; exact List.mem_singleton_self _, hq⟩)
    · obtain ⟨-, hnw, hb⟩ := hm (pv'.ptr, pv'.cap.toNat) (by rw [hnewB]; exact List.mem_singleton_self _)
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hq
      exact (hb i hi).1
  have hown : ∀ q, σ2.own q → σ1.own q ∨ (m2.dmem.get? q).isNone ∨ InRegions (pv.block 1) q := fun q ho => by
    rcases hpost.2.2.2.2.1 q ho with h1 | h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, h1⟩)
    · exact .inr (.inr h1)
    · exact h1.elim
  have hready := hD.2.2.1
  have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → m2.dmem.get? q = m1.dmem.get? q := fun hT q hq =>
    a.same q fun hr => (reads_off_call h e c (.inl (.inl ⟨hT, .inr (.inl hq)⟩))).2.2.1
      (ProverAsm.Transcript.X64Tier.InRange.mono hr (by decide))
  have hreads : ∀ q, PoolReads pool wp T cell sc.tbs sc.off m2.dmem q →
      ¬ σ1.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRegions (pv.block 1) q := fun q hq =>
    reads_off_call h e c (hq.imp_left (Or.imp_left (ProverX64V3Clmul.Runtime.poolMem_congr_of harr q).mp))
  -- `add_root` is a call that dispatches, with no new lines, and frees the proof's old block
  have hD3 : DispatchRt rt σ1 σ2 pool wp cell T { sc with lines := lines } (pv.block 1) lines m2 m3 := by
    refine DispatchRt.of_swap (new := pv'.block 1) ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.1⟩ hready
      hpost.2.2.2.2.2.2 hpost.1.2 (fun q hq hm => hpost.2.2.2.1 q ?_) hswap (fun b hb _ q hq => ?_) hown
      (fun i hi hpos hb => ?_) (fun i hi q hq hb => ?_) (fun q hq hb => ?_) fun i h0 hi hb => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hreads q hq
      rintro (h | h | (h | h | h) | h)
      · exact h1 h
      · exact h2 (Fragment.callee_scratchRet hstk hSx a.rsp
          (ProverAsm.Transcript.X64Tier.InRange.mono h (Nat.le_add_right _ _)))
      · exact h3 (hpsF q h)
      · exact h4 h
      · exact h
      · exact not_none_of_some hm h
    · rw [hnewB, List.mem_singleton] at hb
      subst hb
      exact hnew q hq
    · have hp : 0 < (lineBlock (lines i)).2 := Nat.mul_pos (by decide) hpos
      exact (bclean _ ⟨_, hb, inRange_self hp⟩).2.2 i hi (inRange_self hp)
    · obtain ⟨b, hb, hin⟩ := hb
      exact (h.2.2.2.2.1.1.2.2.2.1 i hi).2.2.2.2.2.2 q hq b (e.block hb).1 hin
    · exact (hreads q (.inl (.inl hq))).2.2.2 hb
    · have hT : 2 ≤ T := by omega
      have hq : InRange (σ0.thr i) threadBytes (σ0.thr i) := inRange_self (by decide)
      refine (block_off hRt e (q := σ0.thr i) ⟨(σ0.thr i, threadBytes), ?_, hq⟩).2.2.2.2
        (shared_of_pool (.inr ⟨hT, .inl (.inl ⟨i, h0, hi, .inl hq⟩)⟩))
      rwa [c.rt.2.2.2.2.2.2.2.2] at hb
  have hkm : KeptOff (CallRel σ0 T sc [] m0.dmem) m0.dmem m2.dmem := fun q hq hm =>
    a.kept q (c.kept q (fun h => hq (.inl h)) hm)
  have hrsp0 : rspOf m3 = rspOf m0 := by
    rw [hrsp, a.rsp]
    exact BitVec.sub_add_cancel _ _
  refine ⟨σ2, pv', ⟨hrsp0, hD.trans hD3 hkm ⟨hRt.2.1, hRt.2.2.1, hRt.2.2.2.2.1⟩ h.2.2.2.2.1
      fun _ hb => absurd hb List.not_mem_nil, fun q hq hm => ?_, fun q hq => ?_, ?_, fun q hq => ?_,
      fun q hq i hi hl => ?_⟩,
    hps, hdf, hpost.1.1, fun o n hon hap q hq => ?_⟩
  · -- what stays data memory
    obtain ⟨h1, h2, -⟩ := clean q fun h => hq (.inl h)
    exact hpost.1.2 q (fun h => h.elim h2 fun h => hq (.inr h)) h1
  · -- what changes
    have hnr : ¬ RtMem σ0 T sc.lines m0.dmem q := by
      rintro (h | h | ⟨i, hi, h⟩)
      · exact hq (.inl (.inr (.inl h)))
      · exact hq (.inl (.inr (.inr (.inl h))))
      · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩))))))
    obtain ⟨h1, h2, -⟩ := clean q hnr
    have e3 : m3.dmem.get? q = m2.dmem.get? q := hpost.2.2.2.1 q (by
      rintro (h | h | (h | h | h) | h)
      · exact h2 h
      · exact hq (.inl (.inl (ProverAsm.Transcript.X64Tier.InRange.mono
          (Fragment.callee_scratch hstk hSx a.rsp h).1 (Nat.sub_le _ _))))
      · exact hq (.inr (.inr (hpsF q h)))
      · exact hq (.inr (.inl h))
      · exact h
      · exact not_none_of_some h1 h)
    have e2 : m2.dmem.get? q = m1.dmem.get? q := a.same q fun hr =>
      hq (.inr (.inr (ProverAsm.Transcript.X64Tier.InRange.mono hr (by decide))))
    exact e3.trans (e2.trans (c.same q fun hw =>
      hq (hw.imp_right fun hw => .inr (commitSlots_frag e hw))))
  · exact (hswap _).mpr (.inr (by rw [hnewB]; exact List.mem_singleton_self _))
  · -- the new block's bytes could change
    by_contra hc
    obtain ⟨h1, h2, -⟩ := clean q fun h => hc (.inl h)
    rcases hnew q hq with h | h | h
    · exact h2 h
    · exact not_none_of_some h1 h
    · exact hc (.inr h)
  · -- the new block holds no scratch line's byte
    have hp : 0 < (lineBlock (lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
    have hpos : 0 < (lines i).2 := by
      unfold lineBlock at hp
      exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp
    have hll : lineBlock (lines i) ∈ σ1.live := (hD.2.2.1.1.2.2.2.1 i hi).2.1 hpos
    have hla := hD.1.2.1
    obtain ⟨hmap, hnw, -⟩ := hla.2.2 _ hll
    rcases hnew q hq with h | h | h
    · obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange hnw hl
      exact hla.1 _ hll j hj h
    · obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange hnw hl
      exact not_none_of_some (hmap j hj) h
    · exact (bclean q h).2.2 i hi hl
  · -- the frame but the `ProverState`
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
    have hf : Fragment.InFrag m0 2888 q := e.frame.inFrag_slot hon hq
    have hH := held_frag hRt hS e hf
    obtain ⟨h1, h2, -⟩ := clean q fun h => hH.1 (.inl h)
    refine (hpost.2.2.2.1 q ?_).trans (a.same q (retSlot_frame e hon hq))
    rintro (h | h | (h | h | h) | h)
    · exact h2 h
    · have hlt := (Fragment.callee_scratch hstk hSx a.rsp h).2
      rw [inRange_iff (by rw [hfa o (by omega)]; omega), hfa o (by omega)] at hq
      omega
    · have h : InRange (frameAt m0 960) 288 q := h
      rw [inRange_iff (by rw [hfa o (by omega)]; omega), hfa o (by omega)] at hq
      rw [inRange_iff (by rw [hfa 960 (by omega)]; omega), hfa 960 (by omega)] at h
      omega
    · exact hH.1 (.inr h)
    · exact h
    · exact not_none_of_some h1 h

end

end

end ProverAsm.Commit.X64.Ood.Entry
