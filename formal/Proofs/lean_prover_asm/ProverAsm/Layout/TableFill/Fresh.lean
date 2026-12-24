module

public import Bridge.ProverAsm.Statement.Build.X64
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Layout.FillJob.Kit

/-!
# `Table::fill`: `TABLES`' new buffers

A fill's job states its new `TABLES` buffers by their bytes: each is `Fresh`, the memory the runtime could hand out at
the dispatch's start (`RtMem` of the runtime `σ0` and the scratches' lines `lines0` there; `FillRel`'s last clause,
`gPow_fresh_of_claim`). `gPowBuiltFresh_of_rtMem` turns that into `TableFillPost`'s `GPowBuiltFresh`: a live block of
`σ0` is data memory, none of the runtime's and of positive size (`LiveApart`), so one all of whose bytes the runtime
could hand out is a scratch line, live and apart from every other live block.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- **A block all of whose bytes the runtime could hand out at `d0` is not live in `σ0`, or is a scratch line
there.** -/
theorem not_live_or_line_of_rtMem {σ0 : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines0 : Nat → BitVec 64 × Nat} {d0 : DataMem} (hla : LiveApart σ0 d0)
    (htls : TlsScratch σ0 T tbs off lines0 d0) {b : BitVec 64 × Nat}
    (hf : ∀ i < b.2, RtMem σ0 T lines0 d0 (b.1 + BitVec.ofNat 64 i)) :
    b ∉ σ0.live ∨ ∃ i < T, b = lineBlock (lines0 i) := by
  by_cases hb : b ∈ σ0.live
  · obtain ⟨hmap, -, -, -, hpos, -⟩ := hla.2.2 b hb
    rcases hf 0 hpos with ho | hn | ⟨i, hi, hin⟩
    · exact absurd ho (hla.1 b hb 0 hpos)
    · have := hmap 0 hpos
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
    · refine .inr ⟨i, hi, Classical.byContradiction fun hne ↦ ?_⟩
      -- the line holds a byte, so it is nonempty and live, and two live blocks share `b.1`
      have hlpos : 0 < (lineBlock (lines0 i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
      have hl : lineBlock (lines0 i) ∈ σ0.live :=
        (htls i hi).2.1 (Nat.pos_of_mul_pos_left hlpos)
      have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := ProverAsm.Contract.Layout.inRange_off _ hpos
      exact live_not_both hla hb hl hne hq hin
  · exact .inl hb

/-- **`GPowBuiltFresh` from the bytes**: when `TABLES` is not built at `m`, every byte of its buffers at `m'` is
memory the runtime could hand out at `d0` (the runtime `σ0`, the scratches' lines `lines0`). -/
theorem gPowBuiltFresh_of_rtMem {σ0 : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines0 : Nat → BitVec 64 × Nat} {d0 m m' : DataMem} (hla : LiveApart σ0 d0)
    (htls : TlsScratch σ0 T tbs off lines0 d0)
    (hf : ¬ TablesBuilt m → ∀ b ∈ gPowBlocks m', ∀ i < b.2, RtMem σ0 T lines0 d0 (b.1 + BitVec.ofNat 64 i)) :
    GPowBuiltFresh σ0 T lines0 m m' :=
  fun hnb b hb ↦ not_live_or_line_of_rtMem hla htls (hf hnb b hb)

/-- **`TABLES`' buffers gain only blocks that were not live** (`HeapOld` of `gPowBlocks`), across a call from `m`
(the runtime at `σ`, the scratches holding `lines`) to `m'` (`σ'`, the same `lines`) that keeps a built `TABLES`'
buffers and builds one's from the runtime's memory: such a block, live at `σ`, is a scratch line there
(`not_live_or_line_of_rtMem`), and the job's heap at `m'` is off the lines, so it was not live (`HeapOld`'s third
case, a released old line, does not arise). Lane B's (b-trampfill3). -/
theorem gPow_heapOld {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {m m' : DataMem} (hla : LiveApart σ m) (htls : TlsScratch σ T tbs off lines m)
    (hheap : JobHeap σ' T tbs off lines gPowBlocks m')
    (hbuilt : gPowBlocks m ≠ [] → gPowBlocks m' = gPowBlocks m)
    (hnew : gPowBlocks m = [] → ∀ b ∈ gPowBlocks m', ∀ i < b.2, RtMem σ T lines m (b.1 + BitVec.ofNat 64 i)) :
    ∀ b ∈ gPowBlocks m', b ∈ gPowBlocks m ∨ b ∉ σ.live ∨
      ∃ i < T, b = lineBlock (lines i) ∧ ∀ k < T, b ≠ lineBlock (lines k) := by
  intro b hb
  by_cases h0 : gPowBlocks m = []
  · refine .inr (.inl fun hl ↦ ?_)
    rcases not_live_or_line_of_rtMem hla htls (hnew h0 b hb) with h | ⟨i, hi, rfl⟩
    · exact h hl
    · obtain ⟨-, -, -, -, hpos, -⟩ := hla.2.2 _ hl
      exact ((hheap _ hb).2 _ (ProverAsm.Contract.Layout.inRange_off _ hpos)).2.2 i hi
        (.inr (ProverAsm.Contract.Layout.inRange_off _ hpos))
  · exact .inl (hbuilt h0 ▸ hb)

omit [Kraken.Labels] in
/-- **The blocks a call keeps, from their bytes**: when every byte of a block the call handed out and kept
(`NewLive`) is in one of the blocks `H`, all live after the call, each block live after it that was not live before
it or was a scratch line then is one of `H` or a scratch line after it (`FillJobSpec`'s last clause, the statement's
`NewLiveIn σ σ' T lines lines' H`): live blocks are pairwise apart and nonempty. -/
theorem newLiveIn_of_bytes {σ σ' : RtState} {T : Nat} {lines lines' : Nat → BitVec 64 × Nat} {d : DataMem}
    {H : List (BitVec 64 × Nat)} (hla : LiveApart σ' d) (hH : ∀ b ∈ H, b ∈ σ'.live)
    (h : ∀ p, NewLive σ σ' T lines lines' p → InRegions H p) :
    ∀ b ∈ σ'.live, (b ∉ σ.live ∨ ∃ i < T, b = lineBlock (lines i)) →
      b ∈ H ∨ ∃ i < T, b = lineBlock (lines' i) := by
  intro b hb hn
  by_cases hl : ∃ i < T, b = lineBlock (lines' i)
  · exact .inr hl
  have hpos := (hla.2.2 b hb).2.2.2.2.1
  have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 0) := ProverAsm.Contract.Layout.inRange_off _ hpos
  obtain ⟨g, hg, hin⟩ := h _ ⟨b, hb, hn, fun i hi he ↦ hl ⟨i, hi, he⟩, hq⟩
  by_cases e : b = g
  · exact .inl (e ▸ hg)
  · exact (live_not_both hla hb (hH g hg) e hq hin).elim

end

end ProverAsm.Layout.TableFill
