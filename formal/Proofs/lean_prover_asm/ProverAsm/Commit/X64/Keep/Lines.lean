module

public import ProverAsm.Commit.X64.Keep.Hold

/-!
# `commit_keeping`'s runtime across `transform`'s dispatches

`transform` dispatches on the pool, once a window, and a dispatch may regrow the workers' scratch lines. From
the windows' loop on, the runtime from the start `m0` to a state `d` is a call that dispatches
(`DispatchRt σ0 σ … sc [] lines m0 d`, the scratches holding `lines` at `d`): before the first dispatch with the
start's lines (`rtK_dispatch`), and across each `transform` by `DispatchRt.trans`.

The blocks the fragment hands out (the window's buffer, the table's buffers) stay live across a dispatch only if no
scratch line is one of them, and a dispatch's new lines come from what the runtime could change at its entry
(`RtMem`). So each such block is carried with `OffLines`: no byte of a line is one of its bytes. The start's lines
are live blocks of `σ0` (`offLines_start`); a dispatch's new lines are the runtime's, unmapped or old lines at its
entry, none of which a live block holds (`offLines_step`); and a block off the lines stays live (`live_step`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters

@[expose] public section

/-- No byte of the `T` workers' scratch lines `lines` is one of the block `b`'s. -/
def OffLines (T : Nat) (lines : Nat → BitVec 64 × Nat) (b : BitVec 64 × Nat) : Prop :=
  ∀ i < T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p → ¬ InRange b.1 b.2 p

/-- A byte of a live block is none of the runtime's. -/
theorem live_not_own {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : ¬ σ.own p := by
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hla.2.2 b hb).2.1 hp
  exact hla.1 b hb i hi

/-- A byte of a live block is data memory. -/
theorem live_mapped {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : (d.get? p).isSome := by
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hla.2.2 b hb).2.1 hp
  exact (hla.2.2 b hb).1 i hi

/-- A byte of a scratch line has a line of some size. -/
theorem line_pos {line : BitVec 64 × Nat} {p : BitVec 64} (h : InRange (lineBlock line).1 (lineBlock line).2 p) :
    0 < line.2 := by
  have : 0 < (lineBlock line).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  unfold lineBlock at this
  exact Nat.pos_of_mul_pos_left this

section
variable [Kraken.Labels]

/-- **The start's lines are off a block handed out along the fragment**: each start line with a byte is a live
block of `σ0`, whose bytes are data memory and none of the runtime's at the start. -/
theorem offLines_start {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {m0 d : MachineData}
    (hready : PoolReady σ0 T pool wp cell sc m0.dmem) (hla : LiveApart σ0 m0.dmem) {b : BitVec 64 × Nat}
    (hf : FreshK σ0 σ m0 b d) : OffLines T sc.lines b := by
  intro i hi p hl hp
  obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange hf.2.2.2.1 hp
  have hlive := (hready.2.2.2.1 i hi).2.1 (line_pos hl)
  rcases hf.2.2.2.2 j hj with ho | hu
  · exact live_not_own hla hlive hl ho
  · have := live_mapped hla hlive hl
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- **A dispatch's new lines are off a live block** that was off the old ones: each new line's byte was the
runtime's, unmapped or an old line's at the dispatch. -/
theorem offLines_step {rt : Runtime} {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {lines' : Nat → BitVec 64 × Nat} {d d' : MachineData}
    (hrt : DispatchRt rt σ σ' pool wp cell T sc [] lines' d d') (hla : LiveApart σ d.dmem)
    {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hoff : OffLines T sc.lines b) : OffLines T lines' b := by
  intro i hi p hl hp
  rcases hrt.2.2.2.2.1 i hi p hl with (ho | hu | ⟨j, hj, hq⟩) | ⟨r, hr, -⟩
  · exact live_not_own hla hb hp ho
  · have := live_mapped hla hb hp
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact hoff j hj p hq hp
  · exact absurd hr List.not_mem_nil

/-- **A live block off the lines stays live** across a dispatch that frees nothing. -/
theorem live_step {rt : Runtime} {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {lines' : Nat → BitVec 64 × Nat} {d d' : MachineData}
    (hrt : DispatchRt rt σ σ' pool wp cell T sc [] lines' d d') {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hpos : 0 < b.2) (hoff : OffLines T sc.lines b) : b ∈ σ'.live := by
  refine hrt.2.1 b hb (fun hm => ?_) List.not_mem_nil
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
  have hself : InRange b.1 b.2 b.1 := by
    unfold InRange
    rw [BitVec.sub_self]
    exact hpos
  exact hoff i (List.mem_range.mp hi) b.1 (e ▸ hself) hself

/-- **Before the first dispatch, the runtime along the fragment is a call that dispatches** from the start, the
scratches holding the start's lines. -/
theorem rtK_dispatch {rt : Runtime} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {m0 d : MachineData} (h : RtK rt σ0 T pool wp cell sc m0 σ d) :
    DispatchRt rt σ0 σ pool wp cell T sc [] sc.lines m0 d :=
  ⟨⟨h.1, h.2.1, h.2.2.1⟩, fun b hb hn _ => h.2.2.2.2.1 b hb hn, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    fun i hi _ hp => .inl (.inr (.inr ⟨i, hi, hp⟩)),
    fun b hb hn p hp => .inl ((h.2.2.2.2.2.2.2.1 b hb hn p hp).imp_right .inl),
    fun p hp => (h.2.2.2.1 p hp).imp_right .inl⟩

/-- **A callee's runtime precondition after dispatches**: the runtime from the start a call that dispatches, the
callee entered at the frame's base with `Sr + 8 ≤ S` bytes. What the runtime owns of the callee's stack it owned
at the start, or it was unmapped then: the start's scratch lines are off that stack (`FragmentFrame`). -/
theorem rtPre_dispatch {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 d : MachineData} {lines : Nat → BitVec 64 × Nat}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hk : Kept m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0) : RtPre rt Sr σ d :=
  Fragment.callee_rtPre_on h.2.2.2.1 hSr hd hk hrt.1.1 hrt.1.2.1 hrt.1.2.2 fun a ha ho => by
    rcases hrt.2.2.2.2.2.2 a ho with h1 | h1 | ⟨r, hr, hin⟩
    · exact .inl h1
    · exact .inr h1
    · exfalso
      rw [List.nil_append] at hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact h.2.2.1.stackScratch h.2.2.2.1.1 (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd ha)
        ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩

omit [Kraken.Labels] in
/-- A byte of the scratches' line blocks is one of their regions. -/
theorem blocks_regions {sc : Scratches} {T : Nat} {a : BitVec 64} (h : InRegions ([] ++ sc.blocks T) a) :
    InRegions (sc.regions T) a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩

/-- **The runtime from the start across a walk** that writes only frame slots the fragment writes. -/
theorem dispatchRt_walk {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 d d' : MachineData} {lines : Nat → BitVec 64 × Nat}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → SlotW m0 a) :
    DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d' := by
  have hF := h.2.2.1
  have hstk := h.2.2.2.1.1
  have hfr : ∀ a, W a → Fragment.InFrag m0 2888 a := fun a hw => slotW_frag h (hW a hw)
  have hP : ∀ a, W a → (d.dmem.get? a).isSome →
      ¬ PoolReads pool wp T cell { sc with lines := lines }.tbs { sc with lines := lines }.off d.dmem a :=
    fun a hw _ => not_poolReads_of h hS hrt.2.2.2.1 (.inr (.inr (hW a hw)))
  refine ⟨⟨rt.inv_frame σ _ _ hrt.1.1 fun p hp => hs p fun hw => ?_, LibcWitness.LiveApart.kept hrt.1.2.1 hk,
    LibcWitness.GotSlots.frame hrt.1.2.2 fun l hl i hi => hs _ fun hw => hF.gotApart l hl i hi (hfr _ hw)⟩,
    hrt.2.1, PoolReady.of_agree hrt.2.2.1 hk (fun q hq hm => hs q fun hw => hP q hw hm hq) (fun _ hb => hb)
      (fun _ hb => hb) fun _ ho => .inl ho,
    fun q hq => hrt.2.2.2.1 q (poolMem_back hrt.2.2.1 hs hP hq), hrt.2.2.2.2⟩
  exact hF.not_own hstk hS (X := fun a => InRegions ([] ++ sc.blocks T) a)
    (fun a hx hf => (hF.byte hf).2 (blocks_regions hx)) (fun a ho => hrt.2.2.2.2.2.2 a ho) (hfr p hw) hp

/-- RSP at a call from the frame's base is `8` modulo `16`, the System V entry. -/
theorem rsp_call {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {msg : List K} {m0 d : MachineData} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hd : rspOf d = Fragment.fragBase m0) : (rspOf d).toNat % 16 = 8 := by
  have h8 : 8 ≤ (rspOf m0).toNat := h.2.2.1.1
  have h16 : (rspOf m0).toNat % 16 = 0 := h.2.1
  rw [hd, Fragment.fragBase_toNat h8]
  omega

/-- **The Merkle builder's state along the windows**, a parameter of the assembly the bridge instantiates:
`J os i σ lines d`, after `i` windows, the runtime at `σ`, the scratches holding `lines`, in `d`; `os` the blocks
the fragment holds besides the builder's (`otherBlocks`). -/
abbrev JRel : Type := List (BitVec 64 × Nat) → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop

/-- **The blocks other than the builder's** along the windows: the window's buffer `bb` and the table's two
buffers at `ev` and `tb`. `J` is indexed by them: the sink's writes and `finish`'s miss them. -/
abbrev otherBlocks (m0 : MachineData) (bb : BitVec 64 × Nat) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  bb :: tableBlocks m0 ev tb

/-- **The table off the lines and apart from the window's buffer** `buf`: `NttKe`, each buffer off the scratches'
lines and apart from `buf`. -/
def NttL (σ0 : RtState) (m0 : MachineData) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (buf : BitVec 64 × Nat) (ev tb : BitVec 64) (d : MachineData) : Prop :=
  NttAt d.dmem (frameAt m0 1712) ev tb (codeLogOf m0) ∧
    ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d ∧ OffLines T lines r ∧ Apart buf.1 buf.2 r.1 r.2

/-- The table before the first dispatch is off the start's lines. -/
theorem NttKe.lines {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {m0 d : MachineData}
    {buf : BitVec 64 × Nat} {ev tb : BitVec 64} (hready : PoolReady σ0 T pool wp cell sc m0.dmem)
    (hla : LiveApart σ0 m0.dmem) (h : NttKe σ0 m0 ev tb σ d)
    (hap : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → Apart buf.1 buf.2 r.1 r.2) : NttL σ0 m0 σ T sc.lines buf ev tb d :=
  ⟨h.1, fun r hr hn => ⟨h.2 r hr hn, offLines_start hready hla (h.2 r hr hn), hap r hr hn⟩⟩

end

end

end ProverAsm.Commit.X64.Keep
