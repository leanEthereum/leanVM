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

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64

@[expose] public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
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

end

end ProverAsm.Layout.TableFill
