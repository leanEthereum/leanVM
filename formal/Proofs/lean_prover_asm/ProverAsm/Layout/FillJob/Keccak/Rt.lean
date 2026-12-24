module

public import ProverAsm.Layout.FillJob.Keccak.Facts
public import ProverAsm.Layout.FillJob.Post
public import ProverAsm.Layout.FillJob.Admissible
public import ProverX64V3Clmul.Runtime.Common

/-!
# `KECCAK`'s fill's trampoline: the runtime and `TABLES` along a claim

`RtCur x σ d`: at memory `d`, the runtime is at `σ`, reached from the entry's `σ0` as the claim's
contract states it (`RtStep` with the scratch lines kept), the job's heap (`TABLES`' buffers) in
place, every block handed out and kept since the entry one of `TABLES`' buffers, every block live now
and not at the entry from the memory the runtime could change at the entry, `TABLES` built or
not, as built at the entry if it was, and its buffers off the job's bytes, the windows and the
claim's stack.

- `rtCur_entry`: it holds at the entry with `σ0`;
- `RtCur.frame`: a change of memory in the claim's stack and the windows of the height keeps it;
- `RtCur.block`: so does the block's piece (`FillBlockPost`), to the piece's runtime;
- `RtCur.rtStep`: at the return, `RtStep` from the entry.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels]

/-- The bytes the trampoline itself writes: the claim's stack and the windows of the height. -/
def Ctx.Own (x : Ctx) (p : BitVec 64) : Prop :=
  scratchRet x.m0 x.S p ∨ InRegions (fillColRegions .keccak x.a) p

/-- **The runtime and `TABLES` at memory `d`**, with the runtime at `σ`; the hole left alone since the entry. -/
structure RtCur (x : Ctx) (σ : RtState) (d : DataMem) : Prop where
  rtAt : RtAt x.rt σ d
  tls : TlsScratch σ x.T x.tbs x.off x.lines d
  heap : JobHeap σ x.T x.tbs x.off x.lines gPowBlocks d
  live : ∀ b ∈ x.σ0.live, (∀ i < x.T, b ≠ lineBlock (x.lines i)) → b ∈ σ.live
  own : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p
  newLive : ∀ p, NewLive x.σ0 σ x.T x.lines x.lines p → InRegions (gPowBlocks d) p
  fresh : ∀ b ∈ σ.live, b ∉ x.σ0.live → ∀ p, InRange b.1 b.2 p → RtMem x.σ0 x.T x.lines x.m0.dmem p
  tables : GPowTablesMem (fun _ ↦ True) d
  built : gPowBlocks x.m0.dmem ≠ [] → gPowBlocks d = gPowBlocks x.m0.dmem
  apart : ∀ b ∈ gPowBlocks d, ∀ i < b.2, ¬ x.J (b.1 + BitVec.ofNat 64 i) ∧
    ¬ InRegions (fillColRegions .keccak x.a) (b.1 + BitVec.ofNat 64 i) ∧
    ¬ scratchRet x.m0 x.S (b.1 + BitVec.ofNat 64 i)
  kept : gPowBlocks x.m0.dmem ≠ [] → ∀ p, T56 p ∨ InRegions (gPowBlocks x.m0.dmem) p →
    d.get? p = x.m0.dmem.get? p
  freshB : gPowBlocks x.m0.dmem = [] → ∀ b ∈ gPowBlocks d, ∀ i < b.2,
    RtMem x.σ0 x.T x.lines x.m0.dmem (b.1 + BitVec.ofNat 64 i)
  hole : ∀ p, InHole p → (x.m0.dmem.get? p).isNone → (d.get? p).isNone

variable {x : Ctx}

/-- A window of the height's byte is the job's. -/
theorem Ok.col_J (hx : Ok x) {p : BitVec 64} (h : InRegions (fillColRegions .keccak x.a) p) : x.J p := by
  obtain ⟨r, hr, hin⟩ := h
  refine .inl ⟨r, ?_, hin⟩
  simp only [fillColRegions, fillCols, List.map_map, List.mem_map, List.mem_filter] at hr
  obtain ⟨⟨w, col⟩, ⟨hz, hne⟩, rfl⟩ := hr
  have hw := (List.of_mem_zip hz).1
  have hh : w.2 = x.a.height := (hx.inv.2.2.2.2.1 w hw).resolve_left (by simpa using hne)
  simp only [FillArgs.regions, List.mem_map, Function.comp]
  exact ⟨w, hw, by rw [hh]⟩

omit [Kraken.Labels] in
/-- A byte of a region is its base plus its offset. -/
theorem eq_add_off {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, eq_add_sub b p⟩

/-- **The bytes the trampoline writes are off the runtime**, were data memory at the entry, are no
byte of `TABLES`' 56 and none of its buffers'. -/
theorem Ok.own (hx : Ok x) {σ : RtState} {d : DataMem} (hc : RtCur x σ d) {p : BitVec 64}
    (hp : x.Own p) : ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p ∧ ¬ T56 p ∧
      ¬ InRegions (gPowBlocks d) p := by
  have hb : ¬ InRegions (gPowBlocks d) p := fun ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_off hin
    obtain ⟨h1, h2, h3⟩ := hc.apart b hb i hi
    rcases hp with h | h
    · exact h3 h
    · exact h2 h
  rcases hp with hs | hw
  · obtain ⟨a1, a2, a3, a4⟩ := hx.stackOff hs
    exact ⟨a1, a2, a3, fun h ↦ a4 (.inr (.inr (.inr h))), hb⟩
  · have hJ := hx.col_J hw
    have hoff := hx.offRt p (.inl hJ)
    have hmap := hx.jMapped hJ
    refine ⟨hoff.1, (fun hu ↦ by unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hmap; cases hmap),
      hoff, fun h ↦ ?_, hb⟩
    exact hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hw (.inr (.inr h))

/-- **At the entry**, the runtime at `σ0`. -/
theorem rtCur_entry (hx : Ok x) : RtCur x x.σ0 x.m0.dmem where
  rtAt := hx.rtAt
  tls := hx.tls
  heap := hx.heap.1
  live _ hb _ := hb
  own _ h := .inl h
  newLive _ := fun ⟨_, hb, hn, hl, _⟩ ↦ (hn.elim (· hb) fun ⟨i, hi, e⟩ ↦ hl i hi e).elim
  fresh _ hb hb0 := (hb0 hb).elim
  tables := gPowTablesMem_mono hx.inv.2.2.2.2.2.2.2.2.1.1 fun _ _ ↦ trivial
  built _ := rfl
  apart b hb i _ := by
    have hin : InRegions (gPowBlocks x.m0.dmem) (b.1 + BitVec.ofNat 64 i) := ⟨b, hb, inRange_off _ ‹_›⟩
    obtain ⟨h1, h2⟩ := hx.inv.2.2.2.2.2.2.2.2.1.not_blocks hin
    exact ⟨h1, h2, hx.heap.2 b hb _ (inRange_off _ ‹_›)⟩
  kept _ _ _ := rfl
  freshB h b hb := by rw [h] at hb; cases hb
  hole _ _ h := h

/-- `TABLES`' buffers read only `TABLES`' 56 bytes. -/
theorem gPowBlocks_of_same {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ T56 p) : gPowBlocks d' = gPowBlocks d :=
  gPowBlocks_agree fun p hp ↦ hs p fun h ↦ hW p h hp

/-- **The trampoline's writes keep the runtime and `TABLES`**: a change of memory, keeping mapped
memory mapped, in the claim's stack and the windows of the height. -/
theorem RtCur.frame (hx : Ok x) {σ : RtState} {d d' : DataMem} (hc : RtCur x σ d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : ∀ p, W p → x.Own p) : RtCur x σ d' := by
  have ho := fun p (h : W p) ↦ hx.own hc (hW p h)
  have hnown : ∀ p, W p → ¬ σ.own p := fun p h hp ↦ by
    obtain ⟨a1, a2, -⟩ := ho p h
    exact (hc.own p hp).elim a1 a2
  have hin1 : ∀ q : BitVec 64, InRange q 1 q := fun q ↦ by simp [InRange]
  have hG : gPowBlocks d' = gPowBlocks d := gPowBlocks_of_same hs fun p h ↦ (ho p h).2.2.2.1
  refine ⟨⟨x.rt.inv_frame σ _ _ hc.rtAt.1 fun p hp ↦ hs p fun h ↦ hnown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hc.rtAt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hc.rtAt.2.2 hs
      fun l hl i hi h ↦ (ho _ h).2.2.1.2.1 l hl i hi (hin1 _)⟩,
    fun i hi ↦ ⟨(hc.tls i hi).1.of_sameOutside hk hs fun j hj _ h ↦ (ho _ h).2.2.1.2.2 i hi
      (Or.inl (by
        rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        simp only [scratchCellBytes] at hj ⊢
        omega)), (hc.tls i hi).2.1, (hc.tls i hi).2.2.1, (hc.tls i hi).2.2.2⟩,
    fun b hbm ↦ hc.heap b (hG ▸ hbm), hc.live, hc.own, (by rw [hG]; exact hc.newLive), hc.fresh,
    gPowTablesMem_agree hc.tables fun p hp ↦ hs p fun h ↦ by
      obtain ⟨-, -, -, h4, h5⟩ := ho p h
      exact hp.elim h4 h5,
    by rw [hG]; exact hc.built, by rw [hG]; exact hc.apart,
    fun hne p hp ↦ (hs p fun h ↦ by
      obtain ⟨-, -, -, h4, h5⟩ := ho p h
      exact hp.elim h4 fun hb ↦ h5 (by rw [hc.built hne]; exact hb)).trans (hc.kept hne p hp),
    fun h b hb ↦ hc.freshB h b (hG ▸ hb), fun p hp hn ↦ ?_⟩
  -- the hole: a byte the trampoline writes was data memory at the entry
  rw [hs p fun h ↦ (ho p h).2.1 (by unfold Unm; exact hn)]
  exact hc.hole p hp hn

/-- **The job's bytes and the claim's stack are none of the runtime's memory** along the claim. -/
theorem Ok.notRtMem (hx : Ok x) {σ : RtState} {d : DataMem} (hc : RtCur x σ d)
    (hk : Kept x.m0.dmem d) {p : BitVec 64} (hp : x.J p ∨ scratchRet x.m0 x.S p) :
    ¬ RtMem σ x.T x.lines d p := by
  have hoff := hx.offRt p hp
  have hmap : (x.m0.dmem.get? p).isSome := by
    rcases hp with h | h
    · exact hx.jMapped h
    · have := (hx.stackOff h).2.1
      unfold Unm at this
      cases e : x.m0.dmem.get? p
      · rw [e] at this; exact absurd rfl this
      · rfl
  rintro (h | h | ⟨i, hi, h⟩)
  · rcases hc.own p h with h' | h'
    · exact hoff.1 h'
    · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hmap; cases hmap
  · have := hk p hmap
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact hoff.2.2 i hi (.inr h)

/-- **The memory the runtime may change now** was the runtime's at the entry or not data memory. -/
theorem RtCur.rtMem_entry {σ : RtState} {d : DataMem} (hc : RtCur x σ d) (hk : Kept x.m0.dmem d)
    {p : BitVec 64} (h : RtMem σ x.T x.lines d p) : RtMem x.σ0 x.T x.lines x.m0.dmem p := by
  rcases h with h | h | h
  · exact (hc.own p h).elim .inl fun h' ↦ .inr (.inl h')
  · refine .inr (.inl ?_)
    cases h0 : x.m0.dmem.get? p with
    | none => rfl
    | some v =>
      have := hk p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact .inr (.inr h)

/-- **The block's piece keeps the runtime and `TABLES`**, to the piece's runtime. -/
theorem RtCur.block (hx : Ok x) {σ σ' : RtState} {m m' : MachineData} (hc : RtCur x σ m.dmem)
    (hk0 : Kept x.m0.dmem m.dmem) (hst : RtStep x.rt x.T x.tbs x.off σ x.lines σ' x.lines m m')
    (hheap : JobHeap σ' x.T x.tbs x.off x.lines gPowBlocks m'.dmem)
    (htab : GPowTablesMem (fun _ ↦ True) m'.dmem)
    (hnew : ∀ p, NewLive σ σ' x.T x.lines x.lines p → InRegions (gPowBlocks m'.dmem) p)
    (hbuilt : gPowBlocks m.dmem ≠ [] → gPowBlocks m'.dmem = gPowBlocks m.dmem)
    (hfresh : gPowBlocks m.dmem = [] → ∀ b ∈ gPowBlocks m'.dmem, ∀ i < b.2,
      RtMem σ x.T x.lines m.dmem (b.1 + BitVec.ofNat 64 i))
    (hkeep : gPowBlocks m.dmem ≠ [] → ∀ p, T56 p ∨ InRegions (gPowBlocks m.dmem) p →
      m'.dmem.get? p = m.dmem.get? p) (hhk : HoleKept m m') : RtCur x σ' m'.dmem := by
  obtain ⟨hrt', htls', -, hlive', hown', hfresh'⟩ := hst
  refine ⟨hrt', htls', hheap, fun b hb hl ↦ hlive' b (hc.live b hb hl) hl, fun p hp ↦ ?_,
    fun p ⟨b, hb, hn, hl, hin⟩ ↦ ?_,
    fun b hb hb0 p hp ↦ (Classical.em (b ∈ σ.live)).elim (fun hbs ↦ hc.fresh b hbs hb0 p hp)
      fun hbs ↦ hc.rtMem_entry hk0 (hfresh' b hb hbs p hp),
    htab, fun h ↦ ?_, fun b hb i hi ↦ ?_, fun hne p hp ↦ ?_, fun h0 b hb i hi ↦ ?_,
    fun p hp hn ↦ hhk p hp (hc.hole p hp hn)⟩
  · rcases hown' p hp with h | h | ⟨i, hi, h⟩
    · exact hc.own p h
    · refine .inr ?_
      unfold Unm
      cases e : x.m0.dmem.get? p
      · rfl
      · have := hk0 p (by rw [e]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exfalso
      by_cases h0 : 0 < (x.lines i).2
      · have hbl := (htls' i hi).2.1 h0
        obtain ⟨j, hj, rfl⟩ := eq_add_off h
        exact hrt'.2.1.1 _ hbl j hj hp
      · simp only [Nat.not_lt, Nat.le_zero] at h0
        simp only [InRange, lineBlock, h0, Nat.mul_zero] at h
        omega
  · have hb0 : b ∉ x.σ0.live := hn.elim id fun ⟨i, hi, e⟩ ↦ (hl i hi e).elim
    by_cases hbs : b ∈ σ.live
    · have h1 := hc.newLive p ⟨b, hbs, .inl hb0, hl, hin⟩
      have hne : gPowBlocks m.dmem ≠ [] := fun e ↦ by rw [e] at h1; obtain ⟨_, h, _⟩ := h1; cases h
      rw [hbuilt hne]; exact h1
    · exact hnew p ⟨b, hb, .inl hbs, hl, hin⟩
  · have h0 := hc.built h
    rw [hbuilt (by rw [h0]; exact h), h0]
  · by_cases h0 : gPowBlocks m.dmem = []
    · have hr := hfresh h0 b hb i hi
      have hn : ∀ q, x.J q ∨ scratchRet x.m0 x.S q → ¬ RtMem σ x.T x.lines m.dmem q :=
        fun q hq ↦ hx.notRtMem hc hk0 hq
      exact ⟨fun h ↦ hn _ (.inl h) hr, fun h ↦ hn _ (.inl (hx.col_J h)) hr, fun h ↦ hn _ (.inr h) hr⟩
    · rw [hbuilt h0] at hb
      exact hc.apart b hb i hi
  · have h0 := hc.built hne
    exact (hkeep (by rw [h0]; exact hne) p (by rw [h0]; exact hp)).trans (hc.kept hne p hp)
  · by_cases he : gPowBlocks m.dmem = []
    · exact hc.rtMem_entry hk0 (hfresh he b hb i hi)
    · rw [hbuilt he] at hb
      exact hc.freshB h0 b hb i hi

/-- **At the return**, the runtime stepped from the entry's, the scratch lines kept. -/
theorem RtCur.rtStep {σ : RtState} {m' : MachineData} (hc : RtCur x σ m'.dmem) :
    RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ x.lines x.m0 m' :=
  ⟨hc.rtAt, hc.tls, fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩), hc.live,
    fun p hp ↦ (hc.own p hp).elim .inl fun h ↦ .inr (.inl h), hc.fresh⟩

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
