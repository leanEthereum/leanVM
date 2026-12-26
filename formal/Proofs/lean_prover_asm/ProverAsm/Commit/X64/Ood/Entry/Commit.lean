module

public import ProverAsm.Commit.X64.Ood.Entry.Geo
public import ProverAsm.Commit.X64.Ood.Sample
public import ProverAsm.Commit.X64.Keep.Start

/-!
# What `commit_keeping` leaves for `ood_sample`

`commit_keeping`'s postcondition at 3673 (`CommitPost`), for the bytes `ood_sample`'s entry speaks of. The commitment
frees no block, so all it can change of the runtime's kind is `RtMem`. `Left.byte`: a byte outside `RtMem` is data
memory, none of the runtime's and in no scratch line at 3673; `Left.get_reg`, `Left.get_block`: outside what a
dispatch may write and the frame, it keeps its value (`commit_writes_off`: each part of what `CommitPost` lets
change; `Left.inTask`: `IN_TASK`'s two words). In the frame the fragment writes only `commitSlots`: the `ProverState`
(`960`) and the words `136` and `1696` are none of them (`Left.get_slot`).
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- The frame's slots `commit_keeping` writes, `(offset from RSP, bytes)`: its results, then its clobbered slots. -/
def commitSlots : List (Nat × Nat) :=
  [(2688, 32), (2792, 48), (2720, 72), (2880, 8), (2840, 40), (0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8),
    (144, 8), (160, 8), (192, 8), (240, 40), (296, 8), (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48)]

theorem commitSlots_eq (m : MachineData) : proveCommitLoc.results m ++ proveCommitLoc.frame m =
    commitSlots.map fun s => (frameAt m s.1, s.2) := rfl

/-- They lie in the frame, off the `ProverState` and off the words `136` and `1696`. -/
theorem commitSlots_ok : ∀ s ∈ commitSlots, s.1 + s.2 ≤ 2888 ∧ (s.1 + s.2 ≤ 960 ∨ 1248 ≤ s.1) ∧
    (s.1 + s.2 ≤ 136 ∨ 144 ≤ s.1) ∧ (s.1 + s.2 ≤ 1696 ∨ 1704 ≤ s.1) := by
  decide

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ1 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m1 : MachineData} {lines : Nat → BitVec 64 × Nat}

/-- The two parts of `CommitPost` that speak of all memory. -/
structure Left (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (σ1 : RtState) (lines : Nat → BitVec 64 × Nat) (m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m0
  rt : DispatchRt rt σ0 σ1 pool wp cell T sc [] lines m0 m1
  kept : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem m1.dmem
  same : SameOutside m0.dmem m1.dmem (fun q ↦ DispatchMem S σ0 pool wp T sc m0 q ∨
    InRegions (commitSlots.map fun s => (frameAt m0 s.1, s.2)) q)

/-- **A byte outside `RtMem` that was data memory is so at 3673**, none of the runtime's and in no scratch line. -/
theorem Left.byte (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) {q : BitVec 64}
    (hq : ¬ RtMem σ0 T sc.lines m0.dmem q) : (m1.dmem.get? q).isSome ∧ ¬ σ1.own q ∧
      ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := by
  refine ⟨c.kept q hq ?_, fun ho => ?_, fun i hi hin => ?_⟩
  · by_contra hn
    refine hq (.inr (.inl ?_))
    rw [Option.isNone_iff_eq_none]
    exact Option.not_isSome_iff_eq_none.mp hn
  · rcases c.rt.2.2.2.2.2.2.1 q ho with h | h | h
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (rtMem_of_blocks h)
  · rcases c.rt.2.2.2.2.1 i hi q hin with h | ⟨_, h, -⟩
    · exact hq h
    · exact absurd h List.not_mem_nil

/-- A byte none of the start's changeable memory, off the stack below RSP and the pool's memory, is none that a
dispatch writes. -/
theorem not_dispatch {q : BitVec 64} (hq : ¬ RtMem σ0 T sc.lines m0.dmem q) (hsc : ¬ InRegions (sc.regions T) q)
    (hs : ¬ scratch m0 S q) (hp : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q)) :
    ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  rintro (h | h | h | h | ⟨i, hi, h⟩ | h | h)
  · exact hs h
  · exact hq (.inl h)
  · exact hq (.inr (.inl h))
  · exact hp h
  · exact hsc (inScratch_regions hi h)
  · exact hq (.inl h)
  · exact hq (.inr (.inl h))

/-- A slot that `commit_keeping` writes lies in the frame. -/
theorem commitSlots_frag (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hq : InRegions (commitSlots.map fun s => (frameAt m0 s.1, s.2)) q) : Fragment.InFrag m0 2888 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact e.frame.inFrag_slot (commitSlots_ok s hs).1 hin

/-- **A held region is off each part of what `CommitPost` lets change** (`DispatchMem` and the fragment's slots), in its
order: the callees' stack, the runtime's memory, what is not data memory at the start, the pool's memory, what the
pool's threads write at any time (with two threads or more), the workers' cells and lines, the results and frame
slots. The held regions hold `IN_TASK`'s byte and its `tls_index`. -/
theorem commit_writes_off (hS : 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratch m0 S q ∧ ¬ σ0.own q ∧ ¬ (m0.dmem.get? q).isNone ∧ ¬ PoolMem pool wp T m0.dmem q ∧
      ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧
      (∀ i < T, ¬ InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) ∧
      ¬ InRegions (commitSlots.map fun s => (frameAt m0 s.1, s.2)) q := by
  have hH := held_reg h e hr hq
  obtain ⟨hs, -, hf⟩ := reg_off h.2.2.2.1.1 hS e hr hq
  have hsh : ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) := fun hw =>
    (e.frame.sharedApart.2.2.2.1 q hw).2.2.2
      ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)), hq⟩
  exact ⟨fun hx => hs (ProverAsm.Transcript.X64Tier.InRange.mono hx (Nat.le_add_right _ _)),
    fun ho => hH.1 (.inl (.inl ho)), not_none_of_some hH.some, fun hp => hsh (shared_of_pool (.inl hp)),
    fun hl => hsh (shared_of_pool (.inr hl)), fun i hi hx => hH.2 (inScratch_regions hi hx),
    fun hx => hf (commitSlots_frag e hx)⟩

/-- **A held region keeps its bytes across the commitment**: 3267 to 3673. -/
theorem Left.get_reg (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) : m1.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨hstk, hown, hunm, hpool, hlate, hscr, hslot⟩ := commit_writes_off hS h e hr hq
  refine c.same q ?_
  rintro ((hx | hx | hx | (hx | hx) | ⟨i, hi, hx⟩ | hx | hx) | hx)
  · exact hstk hx
  · exact hown hx
  · exact hunm hx
  · exact hpool hx
  · exact hlate hx
  · exact hscr i hi hx
  · exact hown hx
  · exact hunm hx
  · exact hslot hx

/-- **`IN_TASK`'s two words at 3673**, kept by `commit_keeping`. -/
theorem Left.inTask (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) :
    WordAt m1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
      WordAt m1.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 :=
  inTask_keep (fun _ hr _ hq => c.get_reg hS h e hr hq) e.inTask

/-- **The proof's block is outside `RtMem`**, in no worker's scratch, off the callees' stack, the frame and the pool's
memory. -/
theorem block_off (hRt : RtPre rt S σ0 m0) (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    {q : BitVec 64} (hq : InRegions (pv.block 1) q) : ¬ RtMem σ0 T sc.lines m0.dmem q ∧
      ¬ InRegions (sc.regions T) q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧
      ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) := by
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨hlive, hmap, hnw⟩ := e.block hb
  have hsc : ¬ InRegions (sc.regions T) q := fun hs => e.scratch q hs ⟨b, List.mem_append_left _ hb, hin⟩
  refine ⟨?_, hsc, Fragment.not_scratchRet_of_offStack hRt.1
    (e.regs.entry (List.mem_append_left _ (OodEntry.block_mem hb))).1 hin, fun hf =>
    Fragment.not_apart hnw e.frame.noWrap hin hf (e.frame.stackOffLive b hlive), fun hr =>
    (e.frame.sharedApart.2.2.2.1 q hr).2.2.2
      ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb)), hin⟩⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
  rintro (h | h | ⟨j, hj, h⟩)
  · exact hRt.2.2.1.1 b hlive i hi h
  · exact not_none_of_some (hmap i hi) h
  · exact hsc (blocks_regions ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, h⟩)

/-- **The proof's block keeps its bytes across the commitment.** -/
theorem Left.get_block (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (hRt : RtPre rt S σ0 m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hq : InRegions (pv.block 1) q) : m1.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := block_off hRt e hq
  exact c.same q fun hw => hw.elim (not_dispatch h1 h2
    (fun hs => h3 (ProverAsm.Transcript.X64Tier.InRange.mono hs (Nat.le_add_right _ _)))
    fun hp => h5 (shared_of_pool hp)) fun hw => h4 (commitSlots_frag e hw)

/-- **A frame slot that `commit_keeping` does not write keeps its bytes.** -/
theorem Left.get_slot (c : Left rt S σ0 T pool wp cell sc m0 σ1 lines m1) (hRt : RtPre rt S σ0 m0) (hS : 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {o n : Nat} (hon : o + n ≤ 2888)
    (hap : ∀ s ∈ commitSlots, s.1 + s.2 ≤ o ∨ o + n ≤ s.1) {q : BitVec 64} (hq : InRange (frameAt m0 o) n q) :
    m1.dmem.get? q = m0.dmem.get? q := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  have hf : Fragment.InFrag m0 2888 q := e.frame.inFrag_slot hon hq
  have hH := held_frag hRt hS e hf
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  have hfa : ∀ x, x < 2888 → (frameAt m0 x).toNat = (rspOf m0).toNat + x := fun x hx =>
    toNat_add_ofNat _ _ (by omega)
  have hnw : NoWrap (frameAt m0 o) n := by unfold NoWrap; rw [hfa o (by omega)]; omega
  have hq' := (inRange_iff hnw).mp hq
  rw [hfa o (by omega)] at hq'
  refine c.same q fun hw => hw.elim (not_dispatch (fun h => hH.1 (.inl h)) hH.2 (fun hs => ?_) fun hp => ?_) ?_
  · have hsub := Fragment.sub_toNat hRt.1.1
    have hS0 := hRt.1.1
    unfold scratch at hs
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
    omega
  · exact (e.frame.sharedApart.2.2.2.1 q (shared_of_pool hp)).2.2.2
      ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩
  · rintro ⟨r, hr, hin⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hs1 := (commitSlots_ok s hs).1
    have hsn : 0 < s.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
    rw [inRange_iff (by rw [hfa _ (by omega)]; omega), hfa _ (by omega)] at hin
    have := hap s hs
    omega

/-- **`CommitPost`'s parts on all memory.** -/
theorem left_of_post (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) : ∃ σ1 lines,
    Left rt S σ0 T pool wp cell sc m0 σ1 lines m1 ∧
      (reg m1 .rbp = BitVec.ofNat 64 (frameWord m0 1696) ∧ reg m1 .r13 = BitVec.ofNat 64 (frameWord m0 136) ∧
        reg m1 .r14 = BitVec.ofNat 64 (frameWord m0 1840)) ∧
      (WordAt m1.dmem (frameAt m0 120) 8 (frameWord m0 1992) ∧
        WordAt m1.dmem (frameAt m0 160) 8 (frameWord m0 1832)) ∧
      DigestsAt m1.dmem (frameAt m0 2688) [treeRoot (proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0)
        (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg)] := by
  obtain ⟨σ1, _, _, _, hrsp, hregs, hslots, ⟨lines, hD⟩, hk, hs, hroot, -⟩ := hq
  refine ⟨σ1, lines, ⟨hrsp, hD, hk, hs.mono fun q hq => hq.imp_right fun hq => ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, hroot⟩
  · rw [← commitSlots_eq]
    rcases hq with ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩
    · exact ⟨r, List.mem_append_left _ hr, hin⟩
    · exact ⟨r, List.mem_append_right _ hr, hin⟩
  · exact hregs (.rbp, fun m ↦ BitVec.ofNat 64 (frameWord m 1696)) List.mem_cons_self
  · exact hregs (.r13, fun m ↦ BitVec.ofNat 64 (frameWord m 136)) (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hregs (.r14, fun m ↦ BitVec.ofNat 64 (frameWord m 1840))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hslots (frameAt m0 120, 8, frameWord m0 1992) List.mem_cons_self
  · exact hslots (frameAt m0 160, 8, frameWord m0 1832) (List.mem_cons_of_mem _ List.mem_cons_self)

end

end

end ProverAsm.Commit.X64.Ood.Entry
