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
  have hlive := (hready.2.2.2 i hi).2.1 (line_pos hl)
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
    fun b hb hn p hp => .inl ((h.2.2.2.2.2.2.2 b hb hn p hp).imp_right .inl),
    fun p hp => (h.2.2.2.1 p hp).imp_right .inl⟩

/-- **The table off the lines**: `NttK`, each buffer off the scratches' lines. -/
def NttL (σ0 : RtState) (m0 : MachineData) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (d : MachineData) : Prop :=
  ∃ ev tb, NttAt d.dmem (frameAt m0 1712) ev tb (codeLogOf m0) ∧
    ∀ r ∈ [(ev, 8 * (nttEvals (codeLogOf m0)).length), (tb, tableBytes * codeLogOf m0)], 0 < r.2 →
      FreshK σ0 σ m0 r d ∧ OffLines T lines r

/-- The table before the first dispatch is off the start's lines. -/
theorem NttK.lines {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {m0 d : MachineData}
    (hready : PoolReady σ0 T pool wp cell sc m0.dmem) (hla : LiveApart σ0 m0.dmem) (h : NttK σ0 m0 σ d) :
    NttL σ0 m0 σ T sc.lines d := by
  obtain ⟨ev, tb, hN, hf⟩ := h
  exact ⟨ev, tb, hN, fun r hr hn => ⟨hf r hr hn, offLines_start hready hla (hf r hr hn)⟩⟩

end

end

end ProverAsm.Commit.X64.Keep
