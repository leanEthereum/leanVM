module

public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Contract.Layout.GPowInit
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Witness.X64.Tramp.RtTrack

/-!
# The runtime through a fill's block closure

A block closure (`Contract.Layout.FillBlockSpec`) calls the runtime only through `FillCtx::g_at`'s
`OnceLock::initialize` of `g_pow`'s `TABLES` (`GPowInit.GPowInitSpec`), when it reads `TABLES` unbuilt. `BlockRtAt`
is the runtime's state at a point of the block, from the runtime `σ0` with the workers' scratches holding `lines0` at
the block's start memory `d0`, the runtime now at `σ` in memory `d`: what `FillBlockPost` asks of it at the end
(`RtStep`, the job's heap, `TABLES` in place, the blocks newly live `TABLES`' buffers, a built `TABLES` kept), that
each of `TABLES`' buffers is the start's or was the runtime's memory then, that the start's buffers keep their
bytes (the block's cuts take them as outer memory), and that the hole is left alone since the start (`hole`).

- `BlockRtAt.start`, `BlockRtAt.of_pre`: at the start, from `FillBlockPre`;
- `BlockRtAt.frame`: a write off the runtime, `TABLES` and its buffers, on data memory at the start, keeps it;
- `BlockRtAt.offRt`, `BlockRtAt.not_blocks`: a byte off the runtime at the start and data memory then is off it now,
  and in none of `TABLES`' buffers that the start's do not hold;
- `BlockRtAt.init`: `OnceLock::initialize`, called on an unbuilt `TABLES`, keeps it (its post's `HoleKept`);
- `BlockRtAt.rtStep`: the runtime's step from the start, as `FillBlockPost` states it.

`BlockRtAt.init` takes the initializer's `GPowNewBlocks`: the blocks it leaves newly live are `TABLES`' fresh
buffers, and a `TABLES` it builds has no buffer live at the call.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange inRange_one)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The runtime at a point of the block**, from `σ0`, `lines0` and `d0` at the start, now at `σ` in `d`. -/
structure BlockRtAt (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (σ0 : RtState)
    (lines0 : Nat → BitVec 64 × Nat) (d0 : DataMem) (σ : RtState) (d : DataMem) : Prop where
  rtAt : RtAt rt σ d
  tls : TlsScratch σ T tbs off lines0 d
  live : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (lines0 i)) → b ∈ σ.live
  own : ∀ p, σ.own p → RtMem σ0 T lines0 d0 p
  newb : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ p, InRange b.1 b.2 p → RtMem σ0 T lines0 d0 p
  heap : JobHeap σ T tbs off lines0 gPowBlocks d
  tables : GPowTablesAt σ d
  newLive : ∀ p, NewLive σ0 σ T lines0 lines0 p → InRegions (gPowBlocks d) p
  blocks : ∀ b ∈ gPowBlocks d, b ∈ gPowBlocks d0 ∨ ∀ p, InRange b.1 b.2 p → RtMem σ0 T lines0 d0 p
  keep : gPowBlocks d0 ≠ [] → gPowBlocks d = gPowBlocks d0
  same0 : ∀ p, InRegions (gPowBlocks d0) p → d.get? p = d0.get? p
  kept56 : gPowBlocks d0 ≠ [] → ∀ p, T56 p → d.get? p = d0.get? p
  hole : ∀ p, InHole p → (d0.get? p).isNone → (d.get? p).isNone

/-- The runtime at a point of the block, at some state. -/
def BlockRt (rt : Runtime) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (σ0 : RtState)
    (lines0 : Nat → BitVec 64 × Nat) (d0 d : DataMem) : Prop :=
  ∃ σ, BlockRtAt rt T tbs off σ0 lines0 d0 σ d

variable {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {σ0 σ : RtState}
  {lines0 : Nat → BitVec 64 × Nat} {d0 d : DataMem}

/-! ## `TABLES` -/

/-- **`GPowTablesMem` with other live buffers**: the same `TABLES`, its buffers live as `L'` has them. -/
theorem gPowTablesMem_mono {L L' : BitVec 64 × Nat → Prop} (h : GPowTablesMem L d)
    (hL : ∀ b ∈ gPowBlocks d, L' b) : GPowTablesMem L' d := by
  obtain ⟨hmap, hnw, hal, h3 | ⟨h0, hk⟩⟩ := h
  · exact ⟨hmap, hnw, hal, .inl h3⟩
  refine ⟨hmap, hnw, hal, .inr ⟨h0, fun k hk2 ↦ ?_⟩⟩
  obtain ⟨buf, cap, hc, hbf, hl, hcap, -, hks⟩ := hk k hk2
  exact ⟨buf, cap, hc, hbf, hl, hcap, hL _ (vec_mem_gPowBlocks h0 hk2 hc hbf), hks⟩

/-- Unbuilt, `TABLES` has no buffers. -/
theorem gPowBlocks_unbuilt (h : ¬ TablesBuilt d) : gPowBlocks d = [] := by
  unfold gPowBlocks
  simp only [h, ↓reduceIte]

/-- A byte of `TABLES`' 56 is `TABLES` plus its offset. -/
theorem t56_off {p : BitVec 64} (hp : T56 p) : ∃ i < 56, p = addrOf gPowTablesLabel + BitVec.ofNat 64 i :=
  eq_add_of_inRange hp

end

/-! ## Bytes off the runtime -/

section
variable [Kraken.Labels] {rt : Runtime} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {σ0 σ : RtState}
  {lines0 : Nat → BitVec 64 × Nat} {d0 d : DataMem}

/-- **A byte off the runtime at the start and data memory then is none of the memory it could change.** -/
theorem not_rtMem {p : BitVec 64} (hp : OffRt σ0 T tbs off lines0 p) (hm : (d0.get? p).isSome) :
    ¬ RtMem σ0 T lines0 d0 p := by
  rintro (h | h | ⟨i, hi, hin⟩)
  · exact hp.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hp.2.2 i hi (.inr hin)

/-- **Off the runtime now**: a byte off it at the start and data memory then. -/
theorem BlockRtAt.offRt (h : BlockRtAt rt T tbs off σ0 lines0 d0 σ d) {p : BitVec 64}
    (hp : OffRt σ0 T tbs off lines0 p) (hm : (d0.get? p).isSome) : OffRt σ T tbs off lines0 p :=
  ⟨fun ho ↦ not_rtMem hp hm (h.own p ho), hp.2.1, hp.2.2⟩

/-- **In none of `TABLES`' buffers now**: a byte off the runtime at the start, data memory then, and in none of the
start's buffers. -/
theorem BlockRtAt.not_blocks (h : BlockRtAt rt T tbs off σ0 lines0 d0 σ d) {p : BitVec 64}
    (hp : OffRt σ0 T tbs off lines0 p) (hm : (d0.get? p).isSome) (h0 : ¬ InRegions (gPowBlocks d0) p) :
    ¬ InRegions (gPowBlocks d) p := by
  rintro ⟨b, hb, hin⟩
  rcases h.blocks b hb with hb0 | hnew
  · exact h0 ⟨b, hb0, hin⟩
  · exact not_rtMem hp hm (hnew p hin)

/-! ## The start -/

/-- **At the start**: the runtime in memory, the workers' scratches in place, the job's heap, `TABLES` in place
(its buffers as any `GPowTablesMem` has them, live by the job's heap) and none of the runtime's. -/
theorem BlockRtAt.start (hrt : RtAt rt σ0 d0) (htls : TlsScratch σ0 T tbs off lines0 d0)
    (hheap : JobHeap σ0 T tbs off lines0 gPowBlocks d0) {L : BitVec 64 × Nat → Prop}
    (hmem : GPowTablesMem L d0) (hT : ∀ p, T56 p → ¬ σ0.own p) :
    BlockRtAt rt T tbs off σ0 lines0 d0 σ0 d0 where
  rtAt := hrt
  tls := htls
  live _ hb _ := hb
  own _ hp := .inl hp
  newb _ hb hn := absurd hb hn
  heap := hheap
  tables := ⟨fun i _ ↦ hT _ (inRange_off _ (by omega)), gPowTablesMem_mono hmem fun b hb ↦ (hheap b hb).1⟩
  newLive _ := by
    rintro ⟨b, hb, hn | ⟨i, hi, rfl⟩, hnl, -⟩
    · exact absurd hb hn
    · exact absurd rfl (hnl i hi)
  blocks _ hb := .inl hb
  keep _ := rfl
  same0 _ _ := rfl
  kept56 _ _ _ := rfl
  hole _ _ h := h

/-- **At the start, from the block's precondition.** -/
theorem BlockRtAt.of_pre {S frameSize bufOff : Nat} {kind : ProverAsm.Model.Witness.Tables.TableKind}
    {FrameAt : FillEnv → FillArgs → Nat → MachineData → Prop} {y : FillEnv} {a : FillArgs} {Fresh : BitVec 64 → Prop} {dd : DataMem}
    {t : Nat} {m : MachineData}
    (h : FillBlockPre rt S frameSize bufOff kind FrameAt T tbs off y a Fresh dd σ0 lines0 t m) :
    BlockRtAt rt T tbs off σ0 lines0 m.dmem σ0 m.dmem := by
  obtain ⟨-, hinv, -, -, -, -, hrt, htls, hheap, hoff, -⟩ := h
  exact BlockRtAt.start hrt htls hheap.1 hinv.2.2.2.2.2.2.2.2.1.1
    fun p hp ↦ (hoff p (.inl (.inr (.inr (.inr hp))))).1

/-! ## A write off the runtime -/

/-- **A write off the runtime, `TABLES` and its buffers keeps it**, mapped memory kept mapped, its bytes data memory
at the start. -/
theorem BlockRtAt.frame (h : BlockRtAt rt T tbs off σ0 lines0 d0 σ d) {d' : DataMem} (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → OffRt σ T tbs off lines0 p ∧ ¬ T56 p ∧ ¬ InRegions (gPowBlocks d) p ∧ (d0.get? p).isSome) :
    BlockRtAt rt T tbs off σ0 lines0 d0 σ d' := by
  have hT : ∀ p, T56 p ∨ InRegions (gPowBlocks d) p → d'.get? p = d.get? p := fun p hp ↦
    hs p fun hw ↦ by
      rcases hp with hp | hp
      · exact (hW p hw).2.1 hp
      · exact (hW p hw).2.2.1 hp
  have hb : gPowBlocks d' = gPowBlocks d := gPowBlocks_agree fun p hp ↦ hT p (.inl hp)
  have hcell : ∀ i < T, ∀ j < scratchCellBytes, ¬ W (scratchCell (tbs i) off + BitVec.ofNat 64 j) :=
    fun i hi j hj hw ↦ (hW _ hw).1.2.2 i hi (.inl (inRange_off _ hj))
  refine ⟨⟨rt.inv_frame σ _ _ h.rtAt.1 fun p hp ↦ hs p fun hw ↦ (hW p hw).1.1 hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.rtAt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.rtAt.2.2 hs
      fun l hl i hi hw ↦ (hW _ hw).1.2.1 l hl i hi (inRange_one.mpr rfl)⟩,
    fun i hi ↦ ⟨(h.tls i hi).1.of_sameOutside hk hs fun j hj _ ↦ hcell i hi j hj,
      (h.tls i hi).2.1, (h.tls i hi).2.2.1, (h.tls i hi).2.2.2⟩,
    h.live, h.own, h.newb, ?_, ⟨h.tables.1, gPowTablesMem_agree h.tables.2 hT⟩, ?_, ?_, ?_, ?_,
    fun hne p hp ↦ (hT p (.inl hp)).trans (h.kept56 hne p hp), fun p hp hn ↦ ?_⟩
  · intro b hb'
    rw [hb] at hb'
    exact h.heap b hb'
  · intro p hp
    rw [hb]
    exact h.newLive p hp
  · intro b hb'
    rw [hb] at hb'
    exact h.blocks b hb'
  · intro hne
    rw [hb]
    exact h.keep hne
  · intro p hp
    have hne : gPowBlocks d0 ≠ [] := by
      obtain ⟨b, hb0, -⟩ := hp
      exact List.ne_nil_of_mem hb0
    refine (hs p fun hw ↦ (hW p hw).2.2.1 ?_).trans (h.same0 p hp)
    rw [h.keep hne]
    exact hp
  · rw [hs p fun hw ↦ by have := (hW p hw).2.2.2; rw [Option.isNone_iff_eq_none.mp hn] at this; cases this]
    exact h.hole p hp hn

/-! ## `TABLES`' initializer -/

omit [Kraken.Labels] in
theorem apart_symm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := by
  unfold Apart at h ⊢
  omega

omit [Kraken.Labels] in
/-- Two apart blocks that do not wrap share no byte. -/
theorem not_both_of_apart {a b p : BitVec 64} {n k : Nat} (hap : Apart a n b k) (hna : NoWrap a n)
    (hnb : NoWrap b k) (ha : InRange a n p) (hb : InRange b k p) : False := by
  rw [ProverX64V3Clmul.Runtime.inRange_iff hna] at ha
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnb] at hb
  unfold Apart at hap
  omega

/-- **`TABLES`' initializer keeps the runtime**, called with `TABLES` unbuilt from `d1` (the runtime at `σ`) and
returning at `d2` (at `σ'`): its postcondition (`GPowNewBlocks` among it), the start's mapped memory kept, and the
workers' `SCRATCH` cells off the call's stack and `TABLES`' bytes in no worker's scratch. -/
theorem BlockRtAt.init {S : Nat} {d1 d2 : MachineData} {σ' : RtState}
    (h : BlockRtAt rt T tbs off σ0 lines0 d0 σ d1.dmem) (hk0 : Kept d0 d1.dmem) (hun : ¬ TablesBuilt d1.dmem)
    (hpost : RtPost rt S σ σ' T56 d1 d2) (hkl : KeepsLive σ σ') (htab : GPowTablesAt σ' d2.dmem) (hh : HoleKept d1 d2)
    (hfr : ProverAsm.Contract.Layout.GPowInit.GPowNewBlocks S σ σ' d1 d2)
    (hcell : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ scratch d1 S p)
    (hTs : ∀ i < T, ∀ p, T56 p → ¬ InScratch (scratchCell (tbs i) off) (lines0 i) p) :
    BlockRtAt rt T tbs off σ0 lines0 d0 σ' d2.dmem := by
  obtain ⟨hsv, hinv, hla, hso, hown', hgot⟩ := hpost
  have hb1 : gPowBlocks d1.dmem = [] := gPowBlocks_unbuilt hun
  have notOwnT : ∀ p, T56 p → ¬ σ'.own p := fun p hp ho ↦ by
    obtain ⟨i, hi, rfl⟩ := t56_off hp
    exact htab.1 i hi ho
  have unm0 : ∀ p, (d1.dmem.get? p).isNone → (d0.get? p).isNone := fun p hn ↦ by
    cases h0 : d0.get? p
    · rfl
    · have := hk0 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this; cases this
  -- each buffer is new, its bytes the runtime's or unmapped at the call
  have hnotLive : ∀ b ∈ gPowBlocks d2.dmem, b ∉ σ.live := hfr.2 hun
  have newIn : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ gPowBlocks d2.dmem := fun b hb hn ↦ (hfr.1 b hb hn).1
  have freshMem : ∀ b ∈ gPowBlocks d2.dmem, ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d1.dmem.get? p).isNone :=
    fun b hb p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      have hf := (hfr.1 b (gPowBlocks_live htab.2 b hb) (hnotLive b hb)).2
      rcases (hf.1.2.2 j hj).1 with h' | h' | h'
      · exact .inl h'
      · exact .inr h'
      · exact h'.elim
  have cellMapped : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p →
      (d1.dmem.get? p).isSome := fun i hi p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact (h.tls i hi).1.2.2.2.2.2.2.2.2.1 j hj
  have cellNotOwn : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ σ.own p :=
    fun i hi p hp ↦ ((h.tls i hi).2.2.2 p hp).1
  have cellNotT : ∀ i < T, ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → ¬ T56 p :=
    fun i hi p hp hT ↦ hTs i hi p hT (.inl hp)
  refine ⟨⟨hinv, hla, hgot⟩, fun i hi ↦ ⟨?_, fun hpos ↦ hkl _ ((h.tls i hi).2.1 hpos), (h.tls i hi).2.2.1,
    fun p hp ↦ ⟨fun ho ↦ ?_, ((h.tls i hi).2.2.2 p hp).2⟩⟩, fun b hb hnl ↦ hkl _ (h.live b hb hnl), fun p hp ↦ ?_, fun b hb hn0 p hp ↦ ?_, ?_, htab,
    ?_, ?_, ?_, ?_, ?_, fun p hp hn ↦ hh p hp (h.hole p hp hn)⟩
  · -- the scratch cell is kept
    refine (h.tls i hi).1.of_sameOutside hsv.2 hso fun j hj hm hR ↦ ?_
    have hin := inRange_off (scratchCell (tbs i) off) hj
    rcases hR with hR | hR | hR | hR
    · exact cellNotOwn i hi _ hin hR
    · exact hcell i hi _ hin hR
    · exact cellNotT i hi _ hin hR
    · rw [Option.isNone_iff_eq_none.mp hR] at hm; cases hm
  · -- the cell is none of the runtime's now
    rcases hown' p ho with h' | h' | h'
    · exact cellNotOwn i hi p hp h'
    · have := cellMapped i hi p hp
      rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
    · exact cellNotT i hi p hp h'
  · -- what the runtime owns now
    rcases hown' p hp with h' | h' | h'
    · exact h.own p h'
    · exact .inr (.inl (unm0 p h'))
    · exact absurd hp (notOwnT p h')
  · -- a block newly live since the start
    by_cases hbs : b ∈ σ.live
    · exact h.newb b hbs hn0 p hp
    · rcases freshMem b (newIn b hb hbs) p hp with h' | h'
      · exact h.own p h'
      · exact .inr (.inl (unm0 p h'))
  · -- the job's heap
    intro b hb
    have hbl : b ∈ σ'.live := gPowBlocks_live htab.2 b hb
    refine ⟨hbl, fun p hp ↦ ⟨?_, ?_, fun i hi hin ↦ ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact hla.1 b hbl j hj
    · exact fun l hl i hi hg ↦ hgot.2.1 b hbl l hl i hi (by rw [inRange_one.mp hg]; exact hp)
    · have hnot := hnotLive b hb
      rcases hin with hc | hl
      · rcases freshMem b hb p hp with h' | h'
        · exact cellNotOwn i hi p hc h'
        · have := cellMapped i hi p hc
          rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
      · -- a scratch's lines: a live block of `σ`, apart from the new buffer
        have hpos : 0 < (lines0 i).2 := by
          by_contra h0
          simp only [lineBlock, Nat.le_zero.mp (Nat.not_lt.mp h0), Nat.mul_zero, InRange] at hl
          omega
        have hlive : lineBlock (lines0 i) ∈ σ.live := (h.tls i hi).2.1 hpos
        have hne : lineBlock (lines0 i) ≠ b := fun e ↦ hnot (e ▸ hlive)
        have hl' := hkl _ hlive
        have hdis := hla.2.1
        obtain ⟨hmb, hnwb, -⟩ := hla.2.2 b hbl
        obtain ⟨hml, hnwl, -⟩ := hla.2.2 _ hl'
        have : Std.Symm (fun x y : BitVec 64 × Nat ↦ Apart x.1 x.2 y.1 y.2) := ⟨fun _ _ h ↦ apart_symm h⟩
        have hap : Apart (lineBlock (lines0 i)).1 (lineBlock (lines0 i)).2 b.1 b.2 := hdis.forall hl' hbl hne
        exact not_both_of_apart hap hnwl hnwb hl hp
  · -- the blocks newly live since the start are `TABLES`' buffers
    rintro p ⟨b, hb, hn, hnl, hin⟩
    by_cases hbs : b ∈ σ.live
    · have := h.newLive p ⟨b, hbs, hn, hnl, hin⟩
      rw [hb1] at this
      obtain ⟨_, hc, _⟩ := this
      cases hc
    · exact ⟨b, newIn b hb hbs, hin⟩
  · -- each buffer is fresh since the start
    intro b hb
    refine .inr fun p hp ↦ ?_
    rcases freshMem b hb p hp with h' | h'
    · exact h.own p h'
    · exact .inr (.inl (unm0 p h'))
  · -- a built `TABLES` at the start would be built at the call
    intro hne
    exfalso
    rw [h.keep hne] at hb1
    exact hne hb1
  · rintro p ⟨b, hb0, -⟩
    exfalso
    have hne : gPowBlocks d0 ≠ [] := List.ne_nil_of_mem hb0
    rw [h.keep hne] at hb1
    exact hne hb1
  · intro hne
    exfalso
    rw [h.keep hne] at hb1
    exact hne hb1

/-! ## The runtime's step -/

/-- **The runtime's step from the start**, as `FillBlockPost` states it. -/
theorem BlockRtAt.rtStep (h : BlockRtAt rt T tbs off σ0 lines0 d0 σ d) {m0 m : MachineData}
    (h0 : m0.dmem = d0) (h1 : m.dmem = d) : RtStep rt T tbs off σ0 lines0 σ lines0 m0 m := by
  subst h0 h1
  exact ⟨h.rtAt, h.tls, fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩), h.live, h.own, h.newb⟩

end

end

end ProverAsm.Layout.FillJob.Block
