module

public import ProverAsm.Commit.X64.Ood.Entry.Geo

/-!
# `OodPre` after the commitment and `add_root`

`After` is what the way from `commit_keeping`'s start `m0` to 3677 leaves, as one call that dispatches and frees the
proof's block (`DispatchRt`): RSP as at the start, the memory kept but what such a call may release, the bytes changed
only where it may write or in the frame, and the proof's new block `b`, live, of bytes that the way could change, and
no scratch line. `oodPre_of_after` gives `OodPre` from it, `CommitPre` and `OodEntry` at the start, and what the end
state holds: the registers, four frame words, and the `ProverState` of the transcript tier. The regions of `OodPre`
are slots of the frame, held regions, or the proof's block (`Kind`); each clause goes by these three cases.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement (TablesAt RodataSafe TlsIndexAt)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Transcript.X64Tier (inRange_add)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the way from the start `m0` leaves at `m'`**, the runtime at `σ'`, the scratches with `lines`, the proof's
block `b`. -/
structure After (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (pv : VecHdr) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (b : BitVec 64 × Nat)
    (m' : MachineData) : Prop where
  rsp : rspOf m' = rspOf m0
  rt : DispatchRt rt σ0 σ' pool wp cell T sc (pv.block 1) lines m0 m'
  kept : KeptOff (CallRel σ0 T sc (pv.block 1) m0.dmem) m0.dmem m'.dmem
  same : SameOutside m0.dmem m'.dmem (fun q => DispatchMem S σ0 pool wp T sc m0 q ∨ InRegions (pv.block 1) q ∨
    Fragment.InFrag m0 2888 q)
  live : b ∈ σ'.live
  fresh : ∀ q, InRange b.1 b.2 q → CallRel σ0 T sc (pv.block 1) m0.dmem q
  line : ∀ q, InRange b.1 b.2 q → ∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

variable {rt : Runtime} {S : Nat} {σ0 σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64} {m0 m' : MachineData}
  {lines : Nat → BitVec 64 × Nat} {b : BitVec 64 × Nat}

theorem After.some (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {q : BitVec 64}
    (hq : Held σ0 T sc pv m0 q) : (m'.dmem.get? q).isSome :=
  a.kept q hq.1 hq.some

theorem After.own (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {q : BitVec 64}
    (hq : Held σ0 T sc pv m0 q) : ¬ σ'.own q := fun ho => by
  rcases a.rt.2.2.2.2.2.2.1 q ho with h | h | ⟨r, hr, h⟩
  · exact hq.1 (.inl (.inl h))
  · exact hq.1 (.inl (.inr (.inl h)))
  · rcases List.mem_append.mp hr with hr | hr
    · exact hq.1 (.inr ⟨r, hr, h⟩)
    · exact hq.1 (.inl (rtMem_of_blocks ⟨r, hr, h⟩))

theorem After.regions (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {q : BitVec 64}
    (hq : Held σ0 T sc pv m0 q) : ¬ InRegions ({ sc with lines := lines }.regions T) q := by
  rintro ⟨r, hr, hin⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hq.2 ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self⟩, hin⟩
  · rw [List.mem_singleton.mp hr] at hin
    exact hq.1 (a.rt.2.2.2.2.1 i (List.mem_range.mp hi) q hin)

theorem After.new (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {q : BitVec 64}
    (hq : Held σ0 T sc pv m0 q) : ¬ InRange b.1 b.2 q := fun h => hq.1 (a.fresh q h)

/-- **A held byte off the stack, the pool's memory and the frame keeps its value.** -/
theorem After.get (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {q : BitVec 64}
    (hq : Held σ0 T sc pv m0 q) (hoff : ¬ scratchRet m0 S q ∧
      ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) ∧ ¬ Fragment.InFrag m0 2888 q) :
    m'.dmem.get? q = m0.dmem.get? q := a.same q (by
  rintro ((h | h | h | h | ⟨i, hi, h⟩ | h | h) | h | h)
  · exact hoff.1 (ProverAsm.Transcript.X64Tier.InRange.mono h (Nat.le_add_right _ _))
  · exact hq.1 (.inl (.inl h))
  · exact hq.1 (.inl (.inr (.inl h)))
  · exact hoff.2.1 h
  · exact hq.2 (inScratch_regions hi h)
  · exact hq.1 (.inl (.inl h))
  · exact hq.1 (.inl (.inr (.inl h)))
  · exact hq.1 (.inr h)
  · exact hoff.2.2 h)

/-- **A held region keeps its bytes.** -/
theorem After.get_reg (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : r ∈ heldR sc m0 msg) {i : Nat} (hi : i < r.2) :
    m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
  a.get (held_reg h e hr (inRange_add _ hi)) (reg_off h.2.2.2.1.1 hS e hr (inRange_add _ hi))

/-- The pool's memory at the end is the start's or its threads'. -/
theorem After.not_pool (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {q : BitVec 64}
    (hq : ¬ (PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q)) : ¬ PoolMem pool wp T m'.dmem q :=
  fun hp => hq (pool_back a.rt (.inl hp))

/-- **The pool's memory at the end is off the statics** that a dispatch reads. -/
theorem After.statics (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m')
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {q : BitVec 64}
    (hp : PoolMem pool wp T m'.dmem q) : ¬ (InRange (addrOf topologyLabel) topoBytes q ∨
      InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) :=
  fun hs => (pool_back a.rt (.inl hp)).elim (fun hp => e.frame.sharedApart.1 q hp hs) fun ⟨hT, hl⟩ => by
    obtain ⟨-, -, hst, hgp⟩ := h.2.2.2.2.1.2.2.1 hT q hl
    rcases hs with hs | hs | hs | hs
    · exact hst (.inl hs)
    · exact hst (.inr (.inl hs))
    · exact hst (.inr (.inr hs))
    · exact hgp hs

/-! ## The regions of `OodPre` at the end -/

/-- **A region of `OodPre` at the end**: a slot of the frame above the return address, a held region, or the proof's
block `b`. -/
inductive Kind (sc : Scratches) (m0 : MachineData) (msg : List K) (b : BitVec 64 × Nat) : BitVec 64 × Nat → Prop
  | slot (o n : Nat) (h8 : 8 ≤ o) (hn : 0 < n) (hle : o + n ≤ 2888) : Kind sc m0 msg b (frameAt m0 o, n)
  | held (r : BitVec 64 × Nat) (hr : r ∈ heldR sc m0 msg) : Kind sc m0 msg b r
  | block : Kind sc m0 msg b b

/-- A frame slot's address. -/
theorem slot_toNat (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {o : Nat} (ho : o < 2888) :
    (frameAt m0 o).toNat = (rspOf m0).toNat + o :=
  toNat_add_ofNat _ _ (by have : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1; omega)

/-- **What a region of `OodPre` must be at the end.** -/
theorem Kind.facts (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') (hS : 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hl : 1 ≤ msg.length)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat}
    (hr : Kind sc m0 msg b r) :
    0 < r.2 ∧ OffStack m0 S r.1 r.2 ∧ GotApart r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ¬ InRegions ({ sc with lines := lines }.regions T) q := by
  have hRt := h.2.2.2.1
  have hstk := hRt.1
  have hsub := Fragment.sub_toNat hstk.1
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := e.frame.2.1
  cases hr with
  | slot o n h8 hn hle =>
    have hfa := slot_toNat e (o := o) (by omega)
    have hin : ∀ q, InRange (frameAt m0 o) n q → Fragment.InFrag m0 2888 q := fun q hq =>
      e.frame.inFrag_slot hle hq
    refine ⟨hn, ⟨by unfold NoWrap; rw [hfa]; omega, by unfold Apart; rw [hfa, hsub]; omega⟩,
      Fragment.GotApart.sub e.frame.gotApart hin, fun q hq => ?_⟩
    have := held_frag hRt hS e (hin q hq)
    exact ⟨a.own this, a.regions this⟩
  | held r hr =>
    have hen := e.regs.entry (held_mem hr)
    exact ⟨heldR_pos hl hr, hen.1, hen.2.2, fun q hq =>
      ⟨a.own (held_reg h e hr hq), a.regions (held_reg h e hr hq)⟩⟩
  | block =>
    have hla := a.rt.1.2.1
    obtain ⟨-, hnw, -, -, hpos, -⟩ := hla.2.2 _ a.live
    have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
    refine ⟨hpos, ⟨hnw, Fragment.apart_of_disjoint hpos (Nat.succ_pos _) hnw hnwS fun q h1 h2 =>
      a.new (held_scr hRt e h2) h1⟩, a.rt.1.2.2.2.1 _ a.live, fun q hq => ⟨fun ho => ?_, ?_⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hq
      exact hla.1 _ a.live i hi ho
    · rintro ⟨r, hr, hin⟩
      obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (a.rt.2.2.1.1.2.2.2.1 i (List.mem_range.mp hi)).2.2.2.2.2.2 q (.inl hin) _ a.live hq
      · rw [List.mem_singleton.mp hr] at hin
        exact a.line q hq i (List.mem_range.mp hi) hin

/-- A region of `OodPre` at the end holds no byte that the start keeps off the frame, the held regions and the
runtime. -/
theorem Kind.not_in (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m')
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {r : BitVec 64 × Nat} (hr : Kind sc m0 msg b r)
    {q : BitVec 64} (hq : Held σ0 T sc pv m0 q)
    (h0 : ¬ InRegions ((Fragment.fragBase m0, 2888 + 8) :: startR sc m0 msg pv) q) : ¬ InRange r.1 r.2 q := by
  intro hin
  cases hr with
  | slot o n h8 hn hle => exact h0 ⟨_, List.mem_cons_self, e.frame.inFrag_slot hle hin⟩
  | held r hr => exact h0 ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hin⟩
  | block => exact a.new hq hin

/-- A frame slot is apart from a held region. -/
theorem slot_held (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) {o n : Nat} (h8 : 8 ≤ o)
    (hle : o + n ≤ 2888) (hn : 0 < n) {r : BitVec 64 × Nat} (hr : r ∈ heldR sc m0 msg) :
    Apart (frameAt m0 o) n r.1 r.2 := by
  have h1 := frame_apart e hr
  have h2 := slot_toNat e (o := 8) (by omega)
  have h3 := slot_toNat e (o := o) (by omega)
  unfold Apart at h1 ⊢
  rw [h2] at h1
  rw [h3]
  omega

/-- The proof's block at the end is apart from a region of held bytes. -/
theorem After.block_apart (a : After rt S σ0 T pool wp cell sc pv m0 σ' lines b m') {r : BitVec 64 × Nat}
    (hpos : 0 < r.2) (hnw : NoWrap r.1 r.2) (hH : ∀ q, InRange r.1 r.2 q → Held σ0 T sc pv m0 q) :
    Apart b.1 b.2 r.1 r.2 := by
  obtain ⟨-, hnwb, -, -, hposb, -⟩ := a.rt.1.2.1.2.2 b a.live
  exact Fragment.apart_of_disjoint hposb hpos hnwb hnw fun q h1 h2 => a.new (hH q h2) h1

end

end

end ProverAsm.Commit.X64.Ood.Entry
