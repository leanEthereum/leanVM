module

public import ProverAsm.Commit.X64.Ood.Eval
public import ProverAsm.Commit.X64.Ood.State

/-!
# `ood_sample`'s entry: what `prove_execution`'s frame gives before the commitment

`ood_sample` starts at 3677 (`OodPre`). Between it and `commit_keeping`'s start (3267, `CommitPre`) run
`commit_keeping` and `ProverState::add_root`. Most of `OodPre` does not speak of either: it says where the frame, the
message, `IN_TASK` and the read-only data lie. `OodEntry` is what `prove_execution` must know at 3267 beside
`CommitPre`: the `ProverState` at `960(%rsp)`, the read-only data that only `ood_sample` reads, and the regions apart.

A byte is `Held` when the runtime cannot change it on the way: none of its memory, data memory, in no worker's scratch
and not in the proof's block, which `add_root` may give back. Every byte that `OodPre` speaks of, but the proof's, is
held (`held_frag`, `held_scr`, `held_reg`, `held_shared`, `held_thread`).
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement (TablesAt RodataSafe TlsIndexAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- `IN_TASK`'s byte. -/
abbrev itR (sc : Scratches) : BitVec 64 × Nat := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)

/-- The message of the commitment, the stack of `ood_sample`. -/
abbrev msgR (m0 : MachineData) (msg : List K) : BitVec 64 × Nat := (proveCommitLoc.msg m0, 8 * msg.length)

/-- The frame above the return address of the function's callees. -/
abbrev frameR (m0 : MachineData) : BitVec 64 × Nat := (frameAt m0 8, 2880)

/-- `OodPre`'s read-only regions. -/
abbrev oodRo : List (BitVec 64 × Nat) := argRo (addrOf inTaskTlsIndexLabel)

/-- The regions of `OodPre` outside the frame that keep their place: the message, `IN_TASK`, the read-only ones. -/
abbrev heldR (sc : Scratches) (m0 : MachineData) (msg : List K) : List (BitVec 64 × Nat) :=
  msgR m0 msg :: itR sc :: oodRo

/-- Those regions and the proof's block. -/
abbrev startR (sc : Scratches) (m0 : MachineData) (msg : List K) (pv : VecHdr) : List (BitVec 64 × Nat) :=
  pv.block 1 ++ heldR sc m0 msg

/-- **What `prove_execution` knows at `commit_keeping`'s start (3267) for `ood_sample`**, beside `CommitPre`:

- `ps`, `ground`: the `ProverState` at `960(%rsp)` holds `sponge` and `proof`, its proof's `Vec` is `pv`, it has no
  opening, and no grind's challenge waits. Source: the transcript's calls before 3267, from `ProverState::new` on.
- `tables`, `vtables`, `worker`, `safe`: the read-only data of `ood_sample` is in memory, none of the runtime's and of
  the pool's. Source: the image (`ProveStatics`, `ImageOpen.worker`).
- `frame`, `scratch`: the frame, the message, `IN_TASK`, the proof's block and the read-only data are apart from what a
  dispatch reads, from the workers' memory and from their scratches. Source: `ProvePre`'s environment, and for the
  blocks the runtime's live blocks.
- `regs`: they are off the stack, none of the runtime's, apart from the GOT slots, and apart but two read-only ones.
  Source: `ProvePre`'s frame, the image's sections and the live blocks.
- `inTask`: the offset word of `IN_TASK`'s `tls_index` is `0`, and the dispatcher's `IN_TASK` byte is data memory and
  `0`. An open premise at 3267. `OodPre` asks the same two words at 3677, where they are proved kept
  (`Left.inTask`, `root_inTask`). `CommitPre` does not give them for one worker (`T = 1`). -/
structure OodEntry (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (sponge : Sponge) (proof : List UInt8) (pv : VecHdr) (p : BitVec 64) (m0 : MachineData) : Prop where
  ps : ProverAsm.Statement.TranscriptTier.ProverStateAt σ0 m0.dmem (frameAt m0 960) sponge proof [] ⟨pv, ⟨0, p⟩, []⟩
  ground : sponge.ground = none
  tables : TablesAt m0 S oodTables
  vtables : VtablesAt m0.dmem (mleEvalVtables ++ fillEqVtables)
  worker : TlsIndexAt m0.dmem (addrOf workerIdTlsIndexLabel)
  safe : RodataSafe σ0 pool wp T m0.dmem oodRo
  frame : FragmentFrame σ0 pool wp cell T sc S 2888 (startR sc m0 msg pv) m0 oodRo
  regs : RegionsRo σ0 m0 S (frameR m0 :: msgR m0 msg :: itR sc :: pv.block 1) oodRo
  scratch : ScratchPre T sc (startR sc m0 msg pv)
  inTask : WordAt m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
    WordAt m0.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0

/-- **A held byte**: the runtime does not change it from the start to `ood_sample`. -/
def Held (σ0 : RtState) (T : Nat) (sc : Scratches) (pv : VecHdr) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ CallRel σ0 T sc (pv.block 1) m0.dmem q ∧ ¬ InRegions (sc.regions T) q

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64} {m0 : MachineData}

theorem held_of {q : BitVec 64} (hm : (m0.dmem.get? q).isSome) (ho : ¬ σ0.own q)
    (hs : ¬ InRegions (sc.regions T) q) (hb : ¬ InRegions (pv.block 1) q) : Held σ0 T sc pv m0 q := by
  refine ⟨?_, hs⟩
  rintro ((h | h | ⟨i, hi, h⟩) | h)
  · exact ho h
  · exact not_none_of_some hm h
  · exact hs (blocks_regions ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩)
  · exact hb h

theorem Held.some {q : BitVec 64} (h : Held σ0 T sc pv m0 q) : (m0.dmem.get? q).isSome := by
  by_contra hn
  have hnone : (m0.dmem.get? q).isNone := by
    rw [Option.isNone_iff_eq_none]
    exact Option.not_isSome_iff_eq_none.mp hn
  exact h.1 (.inl (.inr (.inl hnone)))

/-- The proof's block is live, data memory and does not wrap. -/
theorem OodEntry.block (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {b : BitVec 64 × Nat}
    (hb : b ∈ pv.block 1) : b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 :=
  e.ps.2.1.2.1 b hb

/-- A byte of a region apart from the proof's block is none of it. -/
theorem OodEntry.not_block (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hnw : NoWrap r.1 r.2) (ha : ∀ b ∈ pv.block 1, Apart r.1 r.2 b.1 b.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InRegions (pv.block 1) q := fun ⟨b, hb, hin⟩ =>
  Fragment.not_apart hnw (e.block hb).2.2 hq hin (ha b hb)

theorem OodEntry.block_mem {b : BitVec 64 × Nat} (hb : b ∈ pv.block 1) :
    b ∈ frameR m0 :: msgR m0 msg :: itR sc :: pv.block 1 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))

/-- A held region is one of the entry's. -/
theorem held_mem {r : BitVec 64 × Nat} (hr : r ∈ heldR sc m0 msg) :
    r ∈ (frameR m0 :: msgR m0 msg :: itR sc :: pv.block 1) ++ oodRo := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_append_right _ hr

/-- **The frame is apart from the held regions.** -/
theorem frame_apart (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) : Apart (frameAt m0 8) 2880 r.1 r.2 := by
  have h1 := (List.pairwise_cons.mp e.regs.pw).1
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h1 _ List.mem_cons_self
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact e.regs.cross' (r := frameR m0) List.mem_cons_self hr

/-- **The held regions are apart from the proof's block.** -/
theorem block_apart (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r b : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) (hb : b ∈ pv.block 1) : Apart r.1 r.2 b.1 b.2 := by
  have h2 := List.pairwise_cons.mp (List.pairwise_cons.mp e.regs.pw).2
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h2.1 _ (List.mem_cons_of_mem _ hb)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (List.pairwise_cons.mp h2.2).1 _ hb
  · exact e.regs.cross hr (OodEntry.block_mem hb)

/-- **The held regions are data memory.** -/
theorem held_mapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) : Mapped m0.dmem r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hks, -⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · have := ProverAsm.Transcript.X64Tier.BytesAt.mapped hks.2
    rwa [ks_length] at this
  rcases List.mem_cons.mp hr with rfl | hr
  · exact e.inTask.2.1
  · exact (e.safe r hr).1

/-- The two words of `OodEntry.inTask` across a change of memory that keeps the held regions' bytes. -/
theorem inTask_keep {d d' : DataMem}
    (hk : ∀ r ∈ heldR sc m0 msg, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q)
    (hw : WordAt d (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧ WordAt d (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0) :
    WordAt d' (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧ WordAt d' (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
  refine ⟨hw.1.of_agree fun i hi => ?_, hw.2.of_agree fun i hi =>
    hk (itR sc) (List.mem_cons_of_mem _ List.mem_cons_self) _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)⟩
  rw [show addrOf inTaskTlsIndexLabel + 8#64 + BitVec.ofNat 64 i = addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 (8 + i)
    from addr_add _ 8 i]
  exact hk (addrOf inTaskTlsIndexLabel, 16) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)))) _
    (ProverAsm.Transcript.X64Tier.inRange_add _ (show 8 + i < 16 by omega))

/-! ## The held bytes -/

/-- The stack below the frame and its return slot is held. -/
theorem held_scr (hRt : RtPre rt S σ0 m0) (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    {q : BitVec 64} (hq : scratchRet m0 S q) : Held σ0 T sc pv m0 q := by
  have hstk := hRt.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [Fragment.sub_toNat hstk.1]; have := hstk.1; have := hstk.2.1; omega
  refine held_of ?_ (hRt.2.2.2.1 q hq) (e.frame.stackScratch hq) fun ⟨b, hb, hin⟩ =>
    Fragment.not_scratchRet_of_offStack hstk
      (e.regs.entry (List.mem_append_left _ (OodEntry.block_mem hb))).1 hin hq
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwS hq
  exact hstk.2.2 i hi

/-- The frame with its return slot is held. -/
theorem held_frag (hRt : RtPre rt S σ0 m0) (hS : 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hq : Fragment.InFrag m0 2888 q) : Held σ0 T sc pv m0 q :=
  held_of (e.frame.isSome hRt.1 hS hq) (e.frame.byte hq).1 (e.frame.byte hq).2 fun ⟨b, hb, hin⟩ =>
    Fragment.not_apart (e.block hb).2.2 e.frame.noWrap hin hq (e.frame.stackOffLive b (e.block hb).1)

/-- The held regions' bytes are held. -/
theorem held_reg (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) : Held σ0 T sc pv m0 q := by
  have hen := e.regs.entry (held_mem hr)
  have hbl := e.not_block hen.1.1 (fun b hb => block_apart e hr hb) hq
  have hsc : ¬ InRegions (sc.regions T) q := fun hs => e.scratch q hs ⟨r, List.mem_append_right _ hr, hq⟩
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hen.1.1 hq
  exact held_of (held_mapped h e hr i hi) (hen.2.1 i hi) hsc hbl

/-- What a dispatch reads and what the pool's threads use is data memory. -/
theorem shared_some (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : (m0.dmem.get? q).isSome := by
  have hready := h.2.2.2.2.1
  have hst := e.frame.sharedApart.2.2.2.2.2
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact PoolReady.reads_mapped hready (.inl hq)
  · rw [((hready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho] at hq
    exact (hst hT).1 q (.inl (.inl ⟨i, h0, hi, .inl hq⟩))
  · exact (PoolReady.tlsByte hready hi (.inr (.inl hq))).1
  · exact (hst hT).1 q (.inl hq)

/-- What a dispatch reads and what the pool's threads use is held. -/
theorem held_shared (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : Held σ0 T sc pv m0 q := by
  obtain ⟨-, ho, -, hin⟩ := e.frame.sharedApart.2.2.2.1 q hq
  exact held_of (shared_some h e hq) ho (fun ⟨r, hr, h1⟩ => hin ⟨r, List.mem_append_left _ hr, h1⟩)
    fun ⟨r, hr, h1⟩ => hin ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)), h1⟩

/-- What only the threads' code reads is held. -/
theorem held_thread (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) (hT : 2 ≤ T) {q : BitVec 64}
    (hq : ThreadRo q) : Held σ0 T sc pv m0 q := by
  obtain ⟨-, ho, -, hsc, hrg⟩ := e.frame.sharedApart.2.2.2.2.1 hT q hq
  refine held_of ((e.frame.sharedApart.2.2.2.2.2 hT).1 q (.inr hq)) ho hsc fun ⟨b, hb, hin⟩ => ?_
  have hnw := (e.block hb).2.2
  exact Fragment.not_apart hnw hnw hin hin (e.regs.cross
    (hrg b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) hin) (OodEntry.block_mem hb))

/-! ## Off what the way writes -/

/-- A byte of the frame with its return slot is on the callees' stack or above the return address. -/
theorem frag_cases (hstk : StackOk m0 S) (hS8 : 8 ≤ S)
    (hF : FragmentFrame σ0 pool wp cell T sc S 2888 (startR sc m0 msg pv) m0 oodRo)
    {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) : scratchRet m0 S q ∨ InRange (frameAt m0 8) 2880 q := by
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have h8 := hF.1
  have hsub := Fragment.sub_toNat hstk.1
  have hS := hstk.1
  have hS1 := hstk.2.1
  have hfa : (frameAt m0 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  rw [hF.inFrag_iff] at hq
  unfold scratchRet
  rw [inRange_iff (by rw [hsub]; omega), inRange_iff (by rw [hfa]; omega), hsub, hfa]
  omega

/-- **A held region's byte is off the stack, the pool's memory and the frame.** -/
theorem reg_off (hstk : StackOk m0 S) (hS8 : 8 ≤ S)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    {r : BitVec 64 × Nat} (hr : r ∈ heldR sc m0 msg) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet m0 S q ∧ ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧
      ¬ Fragment.InFrag m0 2888 q := by
  have hen := e.regs.entry (held_mem hr)
  have hs := Fragment.not_scratchRet_of_offStack hstk hen.1 hq
  refine ⟨hs, fun hp => (e.frame.sharedApart.2.2.2.1 q (shared_of_pool hp)).2.2.2
    ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)), hq⟩, fun hf => ?_⟩
  rcases frag_cases hstk hS8 e.frame hf with h1 | h1
  · exact hs h1
  · exact Fragment.not_apart (e.regs.entry (r := frameR m0) (List.mem_append_left _ List.mem_cons_self)).1.1 hen.1.1
      h1 hq (frame_apart e hr)

/-- No read-only region is empty. -/
theorem oodRo_pos {r : BitVec 64 × Nat} (hr : r ∈ oodRo) : 0 < r.2 := by
  have ht : ∀ t ∈ oodTables, 0 < t.2.length := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        exact ht t h
      · obtain ⟨v, h, rfl⟩ := List.mem_map.mp hr
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
        exact show 0 < vtableCall + 8 by decide
    · obtain rfl := List.mem_singleton.mp hr
      exact show 0 < ProverAsm.Statement.TranscriptTier.rcSize by decide
  · unfold ProverAsm.Statement.tlsIndexRegions at hr
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
    exact show 0 < 16 by decide

/-- No held region is empty. -/
theorem heldR_pos (hl : 1 ≤ msg.length) {r : BitVec 64 × Nat} (hr : r ∈ heldR sc m0 msg) : 0 < r.2 := by
  rcases List.mem_cons.mp hr with rfl | hr
  · show 0 < 8 * msg.length
    omega
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Nat.one_pos
  · exact oodRo_pos hr

end

end

end ProverAsm.Commit.X64.Ood.Entry
